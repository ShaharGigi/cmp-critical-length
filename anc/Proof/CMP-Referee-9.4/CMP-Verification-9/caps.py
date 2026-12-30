"""Rational upper bounds for every 2<=b<500 and the large-b rate."""
from math import comb,prod,factorial
from fractions import Fraction as Q
import csv
from pathlib import Path
def check(ok):
    if not ok: raise ArithmeticError("certificate failed")
def cap(b):
    g=Q(17*b,50); r=Q(67 if b<=30 else 83 if b<=62 else 89,100)
    d=g*r; p=int(d); l=(3*b+9)//10; h=b-1-p-l
    check(h>=0)
    F=sum((d-i)**p/(factorial(i)*factorial(p-i)) for i in range(p+1))
    A=prod((3*g+(Q(1,5) if b<=10 else 1)*j)/(3*g+3*j) for j in range(l))
    B=prod(1+(d-j)/(r*l) for j in range(p))
    T=max(1,Q(9 if b<=10 else 7,2)**h/2)
    S=Q(10,9)*g**3*(2+l)/(2*l**3)+Q(1,9)*g**2*(1+l)/l**2+Q(22,567)*g if b<=10 else Q(3*b)
    loss=S*(F*A*B/T)**2
    check(0<loss<1)
    # second calculation in cleared integers, as in Lean
    u=17*b; v=int(100*r);w=u*v
    nf=sum(comb(p,i)*(w-5000*i)**p for i in range(p+1))
    df=5000**p*factorial(p)
    na=prod(3*u+(10 if b<=10 else 50)*j for j in range(l))
    da=prod(3*u+150*j for j in range(l))
    nb=prod((u+50*l)*v-5000*j for j in range(p))
    db=(50*l*v)**p
    nt=max(2**(h+1),(9 if b<=10 else 7)**h)
    dt=2**(h+1)
    ns=630*u**3*(l+2)+126*u**2*50*l*(l+1)+44*u*50**2*l**3 if b<=10 else 3*b
    ds=2*7*81*(50*l)**3 if b<=10 else 1
    check(loss==Q(ns*(nf*na*nb*dt)**2,ds*(df*da*db*nt)**2))
    return b, p,l,h,v,loss
if __name__=='__main__':
    with Path(__file__).with_name('caps.csv').open('w',newline='') as f:
        w=csv.writer(f);w.writerow('b p_cap l h_min r_percent sq_loss_upper_millionths'.split())
        for a,c in [(2,10),(11,30),(31,62),(63,499)]:
            rows=[cap(i) for i in range(a,c+1)]
            w.writerows([*row[:-1],-((-row[-1]*10**6)//1)] for row in rows)
            M=max(rows,key=lambda row:row[-1])
            print(a,c,M[:5],float(M[-1]))
    base=Q(93,25)*Q(79,50)
    eta=base**303*Q(11,16)**150*Q(2,7)**397
    check(eta<Q(97,100)**500)
    check(12*Q(16,11)*Q(7,2)**4<2700)
    check(2700*500*Q(97,100)**500<1)
    print('large-b exponential test passed')
