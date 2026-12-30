"""Independent integer replay of the local pole proof. No floating point or Green data."""
import csv
from decimal import Decimal
import math
from pathlib import Path
import re
import sys
if not __debug__:
    raise RuntimeError('Run with Python assertions enabled')
base=Path(__file__).resolve().parent
def parse(file):
    src=(base.parent/'lean'/file).read_text().split('List ℕ := [')[1].split(']')[0]
    return [int(d) for d in re.findall(r'\d+',src)]
grid=parse('RootTable.lean')
packed=parse('GapGrid.lean')
assert len(grid)==161 and len(packed)==153
M=10000
G=31415
K=10**8
def speed(a,x,q):
    return (q*q-G*G)*x*x<=a*(a+1)*(M*q)**2
def regenerate(a):
    v=grid[a]-2
    assert v>0
    yield v
    for _ in range(40):
        left,right=G,150000
        while right-left>1:
            h=(right+left)//2
            if speed(a,v+h,h):
                left=h
            else:
                right=h
        assert speed(a,v+left,left)
        assert not speed(a,v+left+1,left+1)
        v+=left
        yield v
def pack(L):
    return sum(t*10**(7*i) for i,t in enumerate(L))
roots={a:list(regenerate(a)) for a in range(2,153)}
for a,L in roots.items():
    assert pack(L)==packed[a] and all(0<v<10**7 for v in L)
    for x,y in zip(L,L[1:]):
        assert x<y and speed(a,y,y-x)
def cap(n,d):
    assert d>0 and n>=0
    return K*n//d+1
def score(X,Y,a,b,L,p,Q):
    k=(3*b+9)//10
    h=b-1-k-p
    assert h>=0 and p+1+k<=40
    D=X-L[0]
    w=[max(G*j,L[p+1+j]-X) for j in range(k+1)]
    c=w[-1]
    v=Y+L[0]
    mf=cap(D**3*(X*(2*G+c)+2*c*(G+c)),L[0]*2*G*c**3)
    mb=cap(D**3*(G+v),L[0]*G*v**2)
    # Collect the factors common to every column, and exclude i by exact division.
    r=[X-u for u in L[:p+1]]
    assert min(r)>0 and 2*max(r)<=Y
    common=math.prod(c+v for v in r)
    numA=math.prod(3*Y+2*t for t in w[:k])
    denA=(3*Y)**k
    total=0
    for i,u in enumerate(r):
        num=(common//(c+u))*numA*u**(k+p)
        den=(c*Q)**p*math.factorial(i)*math.factorial(p-i)*denA*math.prod(u+t for t in w[:k])
        if h:
            H=(2*c+3*X)*u
            J=2*c*(3*Y-2*u)
            num*=H**h
            den*=(H+J)*(H+2*J)**(h-1)
        total+=cap(num,den)
    return (mf+mb)*total**2
def blocks(a,b,L,q):
    X,Y=grid[a+b]+2,grid[a+b]-2
    n=next(i for i,v in enumerate(L) if v>=X)
    assert 1<=n<=21 and speed(a,X,q)
    return [score(X,Y,a,b,L,p,q) for p in range(n)]
def residual(m,b):
    a=m-b
    X=grid[m]+2
    D=X-grid[a]+2
    z=10 if b<=10 else 2
    v=67 if b<=30 else 83 if b<=62 else 89
    return not (50*D<=G*17*b and z*D<=X and z*D<=2*(2*a+3)*M and (10000-v*v)*X*X<=10000*a*(a+1)*M*M)
def run():
    records=[]
    count=tight=uniform=0
    for m in range(4,153):
        for b in range(2,m//2+1):
            if not residual(m,b):continue
            a=m-b
            q=33600 if speed(a,grid[m]+2,33600) else G
            L=roots[a]
            vals=blocks(a,b,L,q)
            assert max(vals)<K**3
            flat=[L[0]+G*i for i in range(len(L))]
            baseline=blocks(a,b,flat,q)
            uniform+=int(max(baseline)>=K**3)
            tight+=int(q>G)
            count+=len(vals)
            records.append((m,a,b,q,len(vals),vals.index(max(vals)),max(vals),max(baseline)))
    assert len(records)==2451
    print('6040 local gap steps,',len(records),'pairs,',count,'blocks,',tight,'pairs use the 3.36 bound')
    worst=max(records,key=lambda t:t[6])
    print('Maximum certified ratio',Decimal(worst[6])/K**3,'at (m,a,b,p)',worst[:3]+(worst[5],))
    print('Replacing the local table by 3.1415 steps leaves',uniform,'unresolved pairs')
    import io
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow(['m','a','b','gap_scaled','blocks','worst_p','worst_numerator','flat_numerator'])
    writer.writerows(records)
    path=base/'local.csv'
    if sys.argv[1:]==['--write']:
        path.write_bytes(out.getvalue().encode())
    assert path.read_bytes()==out.getvalue().encode()
if __name__=='__main__':
    run()
