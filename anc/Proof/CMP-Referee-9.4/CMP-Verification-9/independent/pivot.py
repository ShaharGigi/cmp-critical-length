"""A leading pivot vanishes strictly before xi_4. Exact rational Taylor bounds."""
from fractions import Fraction as Q
from math import comb
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def times(a,b):
    z=[x*y for x in a for y in b]
    return (min(z),max(z))
def inv(a):
    assert a[0]*a[1]>0
    return 1/a[1],1/a[0]
def coefficient(x,j,shift,i):
    # [z^i] (1-z)^(-shift) F_j(x/(1-z)).
    v=Q(1);u=Q(0)
    for k in range(61):
        h=2*k+shift
        term=v*(comb(h+i-1,i) if h else int(i==0))
        if k==60:
            # For k>=60, ratio of consecutive binomial factors <=4
            # (i<=2), and the Bessel coefficient ratio decreases.
            assert 4*x*x < 2*(k+1)*(2*j+2*k+3)
            return (min(u,u+term),max(u,u+term))
        u+=term
        v*=-x*x/(2*(k+1)*(2*j+2*k+3))
def green(x):
    d=[coefficient(x,2,0,i) for i in range(3)]
    c=[]
    for i in range(3):
        z=coefficient(x,3,1,i)
        for k in range(1,i+1):z=plus(z,times((-d[k][1],-d[k][0]),c[i-k]))
        c.append(times(z,inv(d[0])))
    return c[-1]
def statement(x,positive):
    f=[coefficient(x,j,0,0) for j in range(2,11)]
    assert f[0][1]<0 and all(lo>0 for lo,hi in f[2:])
    lo,hi=green(x)
    if positive: assert lo>0
    else: assert hi<0
    unit=10**10
    print(x,lo*unit//1,-((-hi*unit)//1),'units of 10^-10')
if __name__=='__main__':
    lo,hi=Q(6),Q(8)
    for step in range(28):
        x=(lo+hi)/2
        c=green(x)
        if c[1]<0:lo=x
        elif c[0]>0:hi=x
        else:raise ArithmeticError
    statement(lo,False)
    statement(hi,True)
    print('decimal display only',float(lo),float(hi))
