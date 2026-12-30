"""Replay the integer row tests from Lean and extract the finite obligation."""
import csv, io, re, sys
from pathlib import Path
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root=Path(__file__).resolve().parents[1]
table=(root/'lean/RootTable.lean').read_text().split('def grid : List ℕ := [')[1].split(']')[0]
grid=list(map(int,re.findall(r'[0-9]+',table)))
assert len(grid)==161 and grid[:2]==[0,0]
D=10000
def verify(n,upper):
    t=grid[n]+(2 if upper else -2)
    d=2*n+3
    v=10**9
    w=0 if upper else v
    assert t>0 and (upper or 2*t<=D*(d+60))
    for i in reversed(range(30)):
        p=D*(d+2*i)*v
        u=max(0,(p+(t-1 if upper else 0))//t-w)
        if upper: assert p<=t*(u+w)
        else: assert t*(u+w)<=p
        w,v=v,u
    if upper: assert v==0
    else: assert v>0
for n in range(2,161):
    verify(n,True)
    verify(n,False)
def tests(m,b):
    a=m-b
    v=67 if b<=30 else 83 if b<=62 else 89
    z=10 if b<=10 else 2
    U=grid[m]+2
    L=grid[a]-2
    d=U-L
    assert 0<L<U
    return [50*d<=31415*17*b, z*d<=U, z*d<=2*(2*a+3)*D,
            (10000-v*v)*U**2<=10000*a*(a+1)*D**2]
def read(fn):
    with fn.open() as f:
        rd=csv.reader(f)
        next(rd)
        out={}
        for m,b,N,k,P,K,j,g in rd:
            pair=(int(m),int(b))
            assert pair not in out and k=='28'
            assert len(j)==int(b)+1 and len(g)==int(b) and j[-1]=='-'
            assert set(j+g)<=set('+-') and j.count('-')==g.count('-')
            out[pair]=(int(N),j,g)
        return out
data=read(root/'finite/verified.csv')
assert data==read(root/'independent/same.csv')
assert set(data)=={(m,b) for m in range(2,161) for b in range(1,m//2+1)}
text=io.StringIO()
writer=csv.writer(text,lineterminator='\n')
writer.writerow(['m','a','b','failed_sufficient_tests','numerator','shift','negative_index','Jacobi_signs','Green_signs'])
alone=together=count=signs=last=passed=0
for (m,b),(N,j,g) in sorted(data.items()):
    if b==1:continue
    flags=tests(m,b)
    if all(flags):
        passed+=1
        continue
    count+=1
    last=m
    signs+=len(j)+len(g)
    failed='+'.join(k for k,value in zip(['distance','relative','dimension','frequency'],flags) if not value)
    alone+=failed=='frequency'
    together+=failed.endswith('+frequency')
    writer.writerow([m,m-b,b,failed,N,28,j.count('-'),j,g])
assert (passed,count,last)==(3790,2451,152)
assert (alone,together,count-alone-together,signs)==(2022,303,126,136555)
path=root/'finite/remaining.csv'
if sys.argv[1:]==['--write']:
    path.write_bytes(text.getvalue().encode())
assert path.read_bytes()==text.getvalue().encode()
print('318 integer root bounds checked,',passed,'splits fit,',count,'remaining,',signs,'matching signs')
