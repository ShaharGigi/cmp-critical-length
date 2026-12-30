"""Independent floating-point evaluations. No part of the proof uses this file.
Interpolate the negative poles and inspect the normalized positive mass using
actual Bessel zeros. Infinite positive tails are truncated for this diagnostic."""
import numpy as np
from scipy.special import spherical_jn, logsumexp
from scipy.optimize import brentq
from concurrent.futures import ProcessPoolExecutor
import csv
from pathlib import Path
from math import ceil
def roots(a,n):
    out=[]; t=float(a)
    def f(x):return spherical_jn(a,x)
    while len(out)<n:
        while f(t)*f(t+3)>0:t+=3
        y=brentq(f,t,t+3);out.append(y);t=y+1.
    return np.asarray(out)
def check(job):
    m,b=job;a=m-b
    x=roots(m,1)[0]; t=roots(a,max(200,2*b+50))
    q=int((t<x).sum()); l=(3*b+9)//10; h=b-q-l
    assert min(abs(t-x))>1e-10 and h>=0
    # first l poles on the right of x are killed
    neg=t[:q]; u=neg/(neg-x)
    null=t[q:q+l]/(t[q:q+l]-x)
    rest=np.r_[-t,t[q+l:]]
    s=rest/(rest-x)
    g=.34*b; L=1/3; H=1+x/(np.pi*l)
    assert np.all(s>L) and np.all(s<H)
    def logprod(A,B,diag=False):
        X=abs(A[:,None]-B[None,:])
        if diag:np.fill_diagonal(X,1.)
        return np.log(X).sum(axis=1)
    den=logprod(u,u,True)+logprod(u,null)
    alpha=np.arccosh(1+2*(L-u)/(H-L))
    den+=np.logaddexp(h*alpha,-h*alpha)-np.log(2)
    # bound the Chebyshev numerator by one at all surviving nodes
    base=logprod(s,u)+logprod(s,null)
    V=base[:,None]-np.log(abs(s[:,None]-u[None,:]))-den
    logneg=np.log(neg)-3*np.log(x-neg)
    logpos=np.log(abs(rest))-3*np.log(abs(rest-x))
    entries=logpos[:,None]-logneg[None,:]+2*V
    trace=logsumexp(entries)/np.log(10)
    delta=x-neg[0];delta0=1.062*b
    # independent product: sum of uniform majorants of each cardinal function
    R=.67 if b<=30 else .83 if b<=62 else .89
    d=g*R;p=q-1;S=.1 if b<=10 else .5
    assert delta<delta0 and delta/x<S and p<=int(d)
    if p:assert np.min(np.diff(neg))>np.pi/R
    assert np.min(np.diff(t))>np.pi
    logA=np.sum(np.log((3*g+2*S*np.arange(l))/(3*g+3*np.arange(l))))
    logB=np.sum(np.log(1+(d-np.arange(p))/(R*l)))
    from scipy.special import gammaln
    i=np.arange(q)
    logF=logsumexp(p*np.log(d-i)-gammaln(i+1)-gammaln(p-i+1))
    logT=max(0,h*np.log(4.5 if b<=10 else 3.5)-np.log(2))
    sup=logsumexp(np.max(V,axis=0))
    assert sup<logA+logB+logF-logT+1e-7 and trace<0
    return m,b,q,l,h,x,delta/b,trace,sup/np.log(10)
if __name__=='__main__':
    jobs=[(161,b) for b in range(2,81)]
    for m in (162,200,256,320,512,768,1000,1024,1536,2048,3072,4096):
        jobs.extend((m,b) for b in sorted(set([2,5,10,11,30,31,62,63,499,500,501,m//20,m//8,m//4,m//3,m//2-1,m//2])) if 2<=b<=m//2)
    with ProcessPoolExecutor(4) as ex,Path(__file__).with_name('stress.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow('m b q canceled degree x D_over_b log10_partial_trace log10_cardinal_sum'.split())
        rows=[]
        for t in ex.map(check,jobs):
            rows.append(t);w.writerow(t)
            if len(rows)%25==0:print(len(rows),t,flush=True);f.flush()
    print(len(rows),max(rows,key=lambda r:r[-2]))
