"""An external arithmetic check of CMP Paper A, Section 9. Python 3.10+.
No code in the original project is imported. Two Lean lists are parsed as
data. With --short, only RootTable.lean is read and no grid is needed.
Run in the kit directory, or pass /path/to/CMP-Verification-9/lean.
"""
from pathlib import Path
from fractions import Fraction as F
from math import prod, factorial
from collections import Counter
from decimal import Decimal
import sys, csv
if not __debug__:
    raise SystemExit("Run without Python -O")
args=[arg for arg in sys.argv[1:] if arg!='--short']
src=Path(args[0]) if args else Path(__file__).parent/'Standalone'
short='--short' in sys.argv
M,G,K=10_000,31_415,10**8
def data(name):
    raw=(src/(name+'.lean')).read_text().split('List ℕ := [',1)[1].split(']',1)[0]
    return list(map(int,raw.split(',')))
C=data('RootTable')
assert len(C)==161 and C[:2]==[0,0]

# Strictly separate all pivots by an interval calculation. x = n/M.
# The tail on j >= stop+1 has norm ||xJ|| < 1/2, so its first inverse
# entry is in [1/2,2]. The corresponding Schur pivot is also in [1/2,2].
# For the first pivot at each j we round the lower endpoint down, upper up.
def indices(n,first):
    stop=2*(n//M+1)+24
    assert stop*M>2*n and first<=stop and n>0
    unit=1<<112
    u,v=unit//2,unit*2
    num=(n*unit)**2
    total=0
    counts={}
    for j in range(stop,first-1,-1):
        den=M*M*(2*j+1)*(2*j+3)
        # 1-C/p increases on each side of 0. Python // floors for either sign.
        u,v=unit+(-num)//(den*u),unit-num//(den*v)
        assert u<=v and (u>0 or v<0),(n,first,j,u,v)
        total+=int(v<0)
        counts[j]=total
    return counts

def certify_steps(a,seq):
    assert seq[0]==C[a]-2
    for x,y in zip(seq,seq[1:]):
        h=y-x
        assert h>=G and (h*h-G*G)*y*y<=a*(a+1)*(M*h)**2,(a,x,y)

def original_grid():
    packed=data('GapGrid')
    assert len(packed)==153
    allrows={}
    for a in range(2,153):
        line=packed[a]
        seq=[]
        for _ in range(41):
            line,l=divmod(line,10**7)
            seq.append(l)
        assert line==0
        certify_steps(a,seq)
        for i,w in enumerate(seq[1:],1):
            # Direct Sturm count on the Jacobi operator, independent of gap propagation.
            assert indices(w,a+1)[a+1]<=i,(a,i,w)
            h=w-seq[i-1]+1
            assert (h*h-G*G)*(w+1)**2>a*(a+1)*(M*h)**2
        allrows[a]=seq
    return allrows

def simple(a):
    r=min(a,7)
    t=C[a]-2
    z=[t,t+31_100+700*r,t+62_200+1_140*r]
    certify_steps(a,z)
    return lambda j: z[j] if j<2 else z[2]+(j-2)*G

def screen(m,b):
    a=m-b
    x=F(C[m]+2,M)
    D=x-F(C[a]-2,M)
    s=F(1,10) if b<=10 else F(1,2)
    R=F(67 if b<=30 else 83 if b<=62 else 89,100)
    return (D<=F(G*17*b,50*M) and D<=x*s and D<=2*(2*a+3)*s and
            1-F(a*(a+1))/x**2<=R**2)

def rounded(n,d):
    assert n>=0 and d>0
    return n*K//d+1

def ratio_str(x):
    return format(Decimal(x)/Decimal(K**3),'.24f')

def evaluate(m,b,L,cs,flat=False):
    a=m-b
    X,Y=C[m]+2,C[m]-2
    t=L(0)
    D=X-t
    assert 0<2*D<=Y and t>0
    Q=33_600
    if (Q*Q-G*G)*X**2>Q*Q*M*M*a*(a+1):
        Q=G
    ell=(3*b+9)//10
    out=[]
    # Loop over p directly until the first impossible lower endpoint.
    p=0
    while L(p)<X:
        h=b-p-ell-1
        assert h>=0
        if not cs and not flat:
            assert p<21 and p+1+ell<=40
        r=[X-L(i) for i in range(p+1)]
        w=[max(j*G,L(p+1+j)-X) for j in range(ell+1)]
        c=w.pop()
        assert min(r)>0 and max(r)<=D and c>0 and min(w)>=0
        # Integrate decreasing reciprocal powers from the first term forward.
        # Combining fractions before rounding is required for the exact published score.
        f=D**3 * (X*(2*G+c)+2*c*(G+c))
        df=2*t*G*c**3
        sr=D**3*(G+t+Y)
        dr=t*G*(t+Y)**2
        mu=rounded(f,df)+rounded(sr,dr)
        caps=[]
        for i,u in enumerate(r):
            # Collect denominators independently via the factorial identity.
            nn=u**p * prod(c+r[j] for j in range(p+1) if j!=i)
            nd=(Q*c)**p * factorial(i)*factorial(p-i)
            pn=u**ell * prod(3*Y+2*v for v in w)
            pd=(3*Y)**ell * prod(u+v for v in w)
            aa=(2*c+3*X)*u
            bb=2*(3*Y-2*u)*c
            assert aa>0 and bb>0
            cn=aa**h
            cd=1 if h==0 else (aa+bb)*(aa+2*bb)**(h-1)
            caps.append(rounded(nn*pn*cn,nd*pd*cd))
        out.append(mu*(sum(x*x for x in caps) if cs else sum(caps)**2))
        p+=1
    assert out and L(p-1)<X<=L(p)
    return out,Q

def main():
    counts={}
    nsep=0
    for m in range(2,161):
        low=m-m//2+1
        left,right=indices(C[m]-2,low),indices(C[m]+2,low)
        assert (left[m+1],right[m+1])==(0,1)
        for b in range(1,m//2+1):
            a=m-b
            l,r=left[a+1],right[a+1]
            assert 1<=l<=r<=b,(m,b,l,r)
            nsep+=int(l!=r)
            counts[m,b]=(l-1,r-1)
    assert len(counts)==6400
    print("Jacobi inertia verified both endpoints of all 159 first-root brackets.")
    print("6400 pairs. Count changes inside closed root brackets:",nsep,flush=True)
    if not short:
        grid=original_grid()
        print("Direct inertia tests passed at all 6040 stored gap endpoints.",flush=True)
    lower={a:simple(a) for a in range(2,159)}
    print("Short variant: two explicit gaps certified for all 157 orders 2..158.",flush=True)
    cur=Counter()
    rec={}
    for m in range(4,161):
        for b in range(2,m//2+1):
            a=m-b
            start,end=counts[m,b]
            def log(what,values):
                assert end<len(values)
                cur[what]+=1
                cur[what+' blocks']+=len(values)
                for p,v in enumerate(values):
                    assert 0<v<K**3,(what,m,a,b,p,v)
                    row=(v,m,a,b,p)
                    rec[what]=max(rec.get(what,()),row)
                    if start<=p<=end:
                        rec[what+' realized']=max(rec.get(what+' realized',()),row)
            if not short:
                if screen(m,b):
                    cur['fits']+=1
                else:
                    assert m<=152 and start==end
                    values,g=evaluate(m,b,grid[a].__getitem__,False)
                    log('original',values)
                    cur['refined']+=int(g==33600)
                    cur['redundant worst']+=int(max(values)>values[start])
                    flat,_=evaluate(m,b,lambda j:C[a]-2+j*G,False,True)
                    cur['flat fails']+=int(max(flat)>=K**3)
                    cur['max p']=max(cur['max p'],len(values)-1)
                    cur['max subscript']=max(cur['max subscript'],len(values)+(3*b+9)//10)
            alt,_=evaluate(m,b,lower[a],True)
            log('short',alt)
            cur['short max p']=max(cur['short max p'],len(alt)-1)
            cur['short max subscript']=max(cur['short max subscript'],len(alt)+(3*b+9)//10)
    assert cur['short']==6241
    if not short:
        assert (cur['fits'],cur['original'],cur['refined'],cur['original blocks'])==(3790,2451,2448,17147)
        assert cur['flat fails']==69 and cur['redundant worst']==472
        assert rec['original']==(990280466770057042817432,6,3,3,0)
        assert rec['original realized']==(989027444217645939639200,14,7,7,2)
    for key in sorted(cur): print(key,cur[key])
    for key,row in sorted(rec.items()):
        print('Peak',key,ratio_str(row[0]),'at (m,a,b,p) =',row[1:])
    print("All strict comparisons passed.")
if __name__=='__main__': main()
