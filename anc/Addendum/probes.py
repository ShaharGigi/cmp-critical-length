"""Boundary checks and negative controls. Run next to independent.py."""
from independent import C, M, G, K, indices, evaluate, screen, simple, data
def shoot(n,x,upper):
    w=[0]*30+[10**9,0 if upper else 10**9]
    a=[(2*n+3+2*j)*M for j in range(31)]
    for i in range(29,-1,-1):
        t=a[i]*w[i+1]
        w[i]=max(0,(-((-t)//x) if upper else t//x)-w[i+2])
    good=(w[0]==0 and w[30]>0 and w[31]==0) if upper else (w[0]>0 and w[30]==w[31] and 2*x<=a[30])
    return good and all((a[i]*w[i+1]<=x*(w[i]+w[i+2]) if upper else
                     a[i]*w[i+1]>=x*(w[i]+w[i+2])) for i in range(30))
for m in range(2,161):
    for j in (0,1):
        x=C[m]+j
        assert shoot(m,x,j)
        assert not shoot(m,x,1-j)
        assert indices(x,m+1)[m+1]==j
print('All 159 tighter brackets pass both shooting and independent inertia.')
print('All 318 reversed one-sided shooting tests are rejected.')
for m in (4,6,10,14,152,153,160):
    c=sum(screen(m,b) for b in range(2,m//2+1))
    print('m',m,'screen',c,'local',m//2-1-c)
a=3
low,high=(C[6]+j for j in (-2,2))
assert indices(low,a+1)[a+1]==indices(high,a+1)[a+1]==2
print('m=6, a=3, b=3: exactly 2 negative poles throughout.')
# Reproduce the single- versus double-step distinction at m=10 and m=14.
for m in (10,14):
    a=b=m//2
    L=simple(a)
    single=lambda i:L(0) if i==0 else L(1)+(i-1)*G
    bad,_=evaluate(m,b,single,True)
    good,_=evaluate(m,b,L,True)
    print('m',m,'one step',max(bad),'two steps',max(good),'threshold',K**3)
    assert max(good)<K**3
    assert max(bad)>=K**3
# The first and last tested parameter values stay covered.
assert [b for b in range(2,77) if not screen(152,b)] == [62]
print("Unique local b at m=152 is 62.")
assert all(screen(m,b) for m in range(153,161) for b in range(2,m//2+1))
print('Boundary at 152/153 checked explicitly.')
