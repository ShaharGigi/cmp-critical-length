"""Audit for revision 9 of the CMP manuscript. Standard library only.

Run with Python 3.10+ and the path of an extracted CMP-Verification-9.
Reads the two Lean tables. No program from that archive is imported.
"""
from fractions import Fraction as F
from pathlib import Path
from functools import cache
from math import prod
import csv
import re
import sys
from decimal import Decimal
from collections import Counter

if not __debug__:
    raise RuntimeError("The audit requires active assertions")
root = Path(sys.argv[1])
lean = root / 'lean'
M, G, K = 10000, 31415, 10**8
radix = 10**7

def array(name):
    body = (lean / (name+'.lean')).read_text().split('List ℕ := [')[1].split(']')[0]
    return list(map(int,body.split(',')))

C = array('RootTable')
rows = array('GapGrid')
assert len(C)==161 and len(rows)==153 and C[:2]==rows[:2]==[0,0]
# Verify the actual declarations and every range, without using the README.
order = []
slices = []
assert {p.name for p in lean.glob('TablePiece*.lean')} == {f'TablePiece{i}.lean' for i in range(18)}
for i in range(18):
    src = (lean / f'TablePiece{i}.lean').read_text()
    lines = [line for line in src.splitlines() if line.startswith('theorem ')]
    assert lines
    for line in lines:
        pat = rf'theorem part{i}_(\d+) : runs (row|gridOK) (\d+) (\d+)=true := by decide \+kernel'
        start,kind,lo,n = re.fullmatch(pat,line).groups()
        assert start==lo and int(n)>0
        if i==0:
            assert kind=='gridOK' and len(lines)==1 and (int(lo),int(n))==(2,151)
        else:
            assert kind=='row'
            order.extend(range(int(lo),int(lo)+int(n)))
            slices.append(f'part{i}_{start}')
assert order==list(range(4,153))
assert re.findall(r'from_runs (part\d+_\d+)',(lean/'TableDone.lean').read_text())==slices
print(f'All {len(slices)} row groups cover 4..152 exactly once, plus one grid group.')

# Positive scale times the spherical series. Evaluate alternating partial
# sums by backward recurrence, keeping a common positive denominator.
# At the cutoff, the first omitted ratio is below 1 and decreasing.
@cache
def sign(a,v):
    assert 0 < v <= C[160]+2
    N=260
    A=v*v
    assert A<2*N*(2*a+2*N+1)*M*M
    # Same denominator for the partial sums ending at N-1 and N.
    lo,hi,den=0,1,1
    for k in range(N,0,-1):
        den*=2*k*(2*a+2*k+1)*M*M
        lo,hi = den-A*hi,den-A*lo
    assert lo<=hi and (lo>0 or hi<0), (a,v)
    return 1 if lo>0 else -1

# With earlier first root strictly to the left and consecutive roots
# at least pi apart, the sign change can only bracket the first root.
prev=G  # the first root for order zero is pi
for a in range(1,161):
    center=44934 if a==1 else C[a]
    assert center+2-prev < G
    assert sign(a,center-2)==1 and sign(a,center+2)==-1
    prev=center-2
print('All 159 root boxes pass an alternating-series check, plus the order-one seed.')

def ok(a,x,h):
    return (h*h-G*G)*x*x <= a*(a+1)*M*M*h*h

def row(a):
    # Decode every scaled bound. Check the actual step and its successor.
    vals=[]
    r=rows[a]
    for _ in range(41):
        r,t=divmod(r,radix)
        vals.append(t)
    assert not r and vals[0]==C[a]-2
    for l,u in zip(vals,vals[1:]):
        h=u-l
        assert G<=h<150000 and ok(a,u,h) and not ok(a,u+1,h+1)
    return vals

L={a:row(a) for a in range(2,153)}
print('All 6040 stored steps pass. Each one-unit increase fails the same comparison.')

def fits(m,b):
    a=m-b
    X=C[m]+2
    D=X-(C[a]-2)
    sigma=F(1,10 if b<=10 else 2)
    R=F(67 if b<=30 else 83 if b<=62 else 89,100)
    return (F(D,G)<=F(17*b,50) and F(D,X)<=sigma and F(D,2*(2*a+3)*M)<=sigma
        and 1-F(a*(a+1)*M*M,X*X)<=R**2)

def up(x):
    assert x>=0
    return K*x.numerator//x.denominator+1

def loss(a,b,p,X,Y,q):
    k=(3*b+9)//10
    h=b-1-p-k
    assert h>=0 and p+1+k<=40
    t=L[a][0]
    r=[X-x for x in L[a][:p+1]]
    w=[max(G*j,L[a][p+1+j]-X) for j in range(k+1)]
    c=w[-1]
    assert c>0 and min(r)>0 and 2*max(r)<=Y
    # First term plus integral, separately for each tail.
    Z=F((X-t)**3,t)
    Sf=Z*(X*(F(1,c**3)+F(1,2*G*c*c))+F(1,c*c)+F(1,G*c))
    Sr=Z*(F(1,(t+Y)**2)+F(1,G*(t+Y)))
    columns=[]
    for i,d in enumerate(r):
        N=prod(F(d,q*abs(i-j))*(1+F(e,c)) for j,e in enumerate(r) if j!=i)
        P=prod((1+F(2*e,3*Y))/(1+F(e,d)) for e in w[:-1])
        A=1+F(2*(3*Y-2*d)*c,(2*c+3*X)*d)
        B=1/(A*(2*A-1)**(h-1)) if h else 1
        columns.append(N*P*B)
    assert (Sf+Sr)*sum(columns)**2<1
    out=(up(Sf)+up(Sr))*sum(map(up,columns))**2
    assert out<K**3
    return out

# The mesh samples have gaps <= G/M < pi. Positive Bessel zeros are
# simple. Every sign change counts one root and no mesh cell contains two.
def actual_p(a,X):
    start=C[a]-2
    prev=sign(a,start)
    assert prev==1
    count=0
    for v in [*range(start+G,X,G),X]:
        this=sign(a,v)
        count+=this!=prev
        prev=this
    return count-1

stored=list(csv.DictReader((root/'finite/local.csv').open()))
pairs=[(m,b) for m in range(4,161) for b in range(2,m//2+1) if not fits(m,b)]
assert [(int(d['m']),int(d['b'])) for d in stored]==pairs
counts=Counter()
result=[]
for (m,b),r in zip(pairs,stored):
    a=m-b
    X,Y=C[m]+2,C[m]-2
    q=33600 if ok(a,X,33600) else G
    n=next(i for i,u in enumerate(L[a]) if u>=X)
    assert 1<=n<=21
    vals=[loss(a,b,p,X,Y,q) for p in range(n)]
    assert [int(r[k]) for k in ['a','gap_scaled','blocks','worst_p','worst_numerator']]==[
        a,q,n,vals.index(max(vals)),max(vals)]
    p=actual_p(a,X)
    p0=actual_p(a,Y)
    assert 0<=p0<=p<n and p-p0<=1
    counts['blocks']+=n
    counts['exact']+=p0==p
    counts['strong']+=q>G
    counts['unused']+=vals[p]<max(vals)
    result.append((m,a,b,n,p0,p,vals[p],max(vals)))
print(f"{len(result)} pairs, {counts['blocks']} blocks, {counts['strong']} use the stronger gap.")
print(f"Both ends have the same pole count for {counts['exact']} of {len(result)} pairs.")
print(f"In {counts['unused']} pairs, the upper-end block beats the worst scanned bound.")
for k in [7,6]:
    row0=max(result,key=lambda row:row[k])
    print(['Upper-end','All-block'][k-6], 'maximum',Decimal(row0[k])/K**3, 'row',row0)
print('m=6, a=b=3:',next(r for r in result if r[:3]==(6,3,3)))
print('Distinct exact sign evaluations',sign.cache_info().currsize)
if len(sys.argv)>2:
    with open(sys.argv[2],'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('m a b n p_at_Y p_at_X score_at_X max_score'.split())
        w.writerows(result)
