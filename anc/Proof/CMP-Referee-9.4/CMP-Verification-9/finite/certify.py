"""Integer interval certificate for all mixed splits. No floating point in the proof.
The optional proposal generator is separate. Failing to separate a sign is fatal."""
import csv, sys
from pathlib import Path
from time import monotonic
from concurrent.futures import ProcessPoolExecutor
ROOT=Path(__file__).resolve().parent
class Undecided(Exception): pass
def check(cond):
    if not cond: raise ArithmeticError("certificate rejected")
def neg(x): return -x[1],-x[0]
def add(x,y): return x[0]+y[0],x[1]+y[1]
def smul(c,x):
    if c>=0:return c*x[0],c*x[1]
    return c*x[1],c*x[0]
def mul(x,y):
    a,b=x;c,d=y
    if a>=0:
        if c>=0:u,v=a*c,b*d
        elif d<=0:u,v=b*c,a*d
        else:u,v=b*c,b*d
    elif b<=0:
        if c>=0:u,v=a*d,b*c
        elif d<=0:u,v=b*d,a*c
        else:u,v=a*d,a*c
    else:
        if c>=0:u,v=a*d,b*d
        elif d<=0:u,v=b*c,a*c
        else:u,v=min(a*d,b*c),max(a*c,b*d)
    return u>>P,-((-v)>>P)
def divn(x,n):
    if n<=0: raise ArithmeticError
    return x[0]//n,-((-x[1])//n)
def inv(x):
    a,b=x
    if a<=0<=b:raise Undecided
    return (S*S)//b,-((-S*S)//a)
def sign(x):
    if x[0]>0:return '+'
    if x[1]<0:return '-'
    raise Undecided
def fixed(n):return n*S,n*S
def inertia(seq,b):
    C=[[seq[i+j] for j in range(b)] for i in range(b)]
    signs=''
    for i in range(b):
        signs+=sign(C[i][i])
        rec=inv(C[i][i])
        for j in range(i+1,b):
            t=mul(C[i][j],rec)
            for k in range(j,b):
                C[j][k]=add(C[j][k],neg(mul(t,C[i][k])))
    return signs
def test(m,N,shift,bits,cap=None):
    global P,S
    P=bits;S=1<<P
    check(m>=2 and N>0 and 0<=shift and 2*shift<=P)
    X=N*N<<(P-2*shift); X=(X,X)
    # At indices >=K+1, squared off-diagonal entries are below 1/4.
    K=2*((N>>shift)+1)+P//2+10
    if cap is None:
        check(K>m and N*2< (K<<shift))
        R=(0,2*S)
    else:
        K=m+450+P
        check(K>m and N<(K<<shift))
        R=(0,2*S)
    B=m//2 if cap is None else min(m//2,cap)
    A={}; sg={}
    for k in range(K,m-B,-1):
        # R_k=(L_k^{-1})_{00}, here k is the first index retained.
        R=inv(add(fixed(1),neg(divn(mul(X,R),(2*k+1)*(2*k+3)))))
        sg[k]=sign(R)
        if k>=m+2: check(sg[k]=='+')
        if k<=m+1:A[k]=R
    check(sg[m+1]=='-')
    out=[]
    for b in range(1,B+1):
        k=m-b+1; d=2*k+1
        # R(z)=(L_k-zI)^{-1}_{00}, as a power series through z^(2b)
        a=[A[k]]
        for i in range(2*b):
            w=(0,0)
            for j in range((i+1)//2):w=add(w,mul(a[j],a[i-j]))
            w=smul(2,w)
            if i%2==0:w=add(w,mul(a[i//2],a[i//2]))
            v=add(divn(mul(X,w),d),smul(2*i-2*k,a[i]))
            v=add(v,smul(2*k-i+1,a[i-1]) if i else fixed(d))
            a.append(divn(v,i+1))
        piv=inertia(a[2:],b)
        jac=''.join(sg[j] for j in range(k,m+2))
        check(jac.count('-')==piv.count('-'))
        out.append([m,b,N,shift,P,K,jac,piv])
    return out
def work(row):
    m,N,shift=map(int,row)
    bits=max(128,4*m)
    while bits<=16384:
        try:return test(m,N,shift,bits)
        except Undecided:bits*=2
    raise ArithmeticError('unresolved signs')
def main(limit):
    start=monotonic()
    with (ROOT/'proposals.csv').open() as f: jobs=list(csv.reader(f))[:limit-1]
    check([int(j[0]) for j in jobs]==list(range(2,limit+1)))
    with (ROOT/'verified.csv').open('w',newline='') as f, ProcessPoolExecutor(5) as pool:
        w=csv.writer(f);w.writerow('m b numerator shift bits K Jacobi_signs Green_signs'.split())
        count=0
        for out in pool.map(work,jobs):
            w.writerows(out);count+=len(out)
            if out[0][0]%10==0 or out[0][0]==limit:
                print('through',out[0][0],count,'cases;',out[0][4],'bits;',round(monotonic()-start,2),'s',flush=True)
                f.flush()
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 160)
