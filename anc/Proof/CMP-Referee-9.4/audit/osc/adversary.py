"""Independent diagnostics. Python 3.10+ and mpmath. No input data or Lean imports."""
from math import factorial, prod
import mpmath as mp

def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)

def jets(m, x):
    # Differentiate f_0, f_1, then the 3-term order recurrence by Leibniz.
    n=2*m+1
    s=[mp.sin(x),mp.cos(x),-mp.sin(x),-mp.cos(x)]
    u=[s[k%4] for k in range(n)]
    if not m:
        return u
    v=[(1-k)*u[k]-x*s[(k+1)%4] for k in range(n)]
    for l in range(1,m):
        u,v=v,[(2*l+1)*v[k]-x*x*u[k]-2*k*x*u[k-1]-k*(k-1)*u[k-2] for k in range(n)]
    return v

def poly(m,r,x):
    p=[0,1,2*m]
    for k in range(1,2*r-3):
        p.append((2*m-k)*p[-1]-x*x*(p[-2]+k*p[-3]))
    return p

def exact(p,r):
    # Expand by the last row of each minor. Use Python integer arithmetic.
    d=[1]+[0]*((1<<r)-1)
    for mask in range(1,1<<r):
        i=mask.bit_count()-1
        d[mask]=sum((-1)**((mask>>(j+1)).bit_count())*p[i+j]*d[mask^(1<<j)]
                    for j in range(r) if mask & (1<<j))
    return d[-1]

def det(p,r):
    return mp.det(mp.matrix([[p[i+j] for j in range(r)] for i in range(r)]))

def probe():
    # A premature sign argument fails even for odd sizes in the allowed range.
    for m,r,points in [(18,9,[7,8,11,12]),(9,6,[1,2,6,7])]:
        vals=[exact(poly(m,r,k),r) for k in points]
        check([int(mp.sign(v)) for v in vals]==[-1,1,1,-1],vals)
        print(f'B({m},{r}) at {points} = {vals}')
    check(all(exact(poly(1,3,k),3)==0 for k in range(8)), 'out-of-range example')
    for m in range(4,41):
        for x in (0,1,2,m-3,m,m+4,2*m,10**5):
            c=4*x**2*(x**2-m*(m-4))**2+(5*m-15)*x**4+(4*m**3+21*m**2-54*m+9)*x**2
            c+=24*m**4-60*m**3+78*m**2-45*m+9
            check(exact(poly(m,5,x),5)==-256*m**3*(m-2)*(m-1)*c<0,(m,x))
    print('296 exact size-five evaluations agree, including repeated arguments.')
    mp.mp.dps=160
    nodes,weights=mp.gauss_quadrature(80,'legendre')
    tol=mp.mpf('1e-70')
    comparisons=roots=0
    for m in range(8):
        h=2*m+1
        fact=[factorial(h)//factorial(h-k) for k in range(h)]
        d=prod(range(1,h+1,2))
        root=mp.besseljzero(m+mp.mpf('0.5'),1)
        for x in map(mp.mpf,('0.02','-2','2',root-mp.mpf('1e-12'),root,root+mp.mpf('1e-12'))):
            j=jets(m,x)
            norm=[v*x**(k-h)*d for k,v in enumerate(j)]
            waves=[mp.exp(1j*x*t) for t in nodes]
            for r in range(1,m+2):
                a=m+1-r
                zero=[mp.beta((k+1)/mp.mpf(2),a+1) if k%2==0 else mp.mpf(0) for k in range(2*r-1)]
                w=[w*(1-t*t)**a*e for w,t,e in zip(weights,nodes,waves)]
                mom=[]
                for k in range(2*r-1):
                    mom.append(mp.fsum(w))
                    w=[v*t for v,t in zip(w,nodes)]
                lhs=det(norm,r)/exact(fact,r)
                rhs=det(mom,r)/det(zero,r)
                check(abs(lhs-rhs)<tol,(m,r,x,lhs,rhs))
                if r>1 and x<=root:
                    check(rhs.real>tol,(m,r,x,rhs))
                if r==1 and x==root:
                    check(abs(lhs)<tol,(m,r,lhs))
                comparisons+=1
    print(f'{comparisons} normalized determinants agree to absolute tolerance 1e-70.')
    for m in [*range(1,13),18,22]:
        for n in (1,2,5,12):
            x=mp.besseljzero(m+mp.mpf('0.5'),n)
            j=jets(m,x)
            check(abs(j[0]/j[1])<tol,(m,n))
            for r in range(2,m+2):
                # Direct unscaled derivatives on the left, polynomial recurrence on the right.
                lhs=det(j,r)*x**(r*(r-2))/j[1]**r
                rhs=det(poly(m,r,x),r)
                check(rhs and lhs and abs(lhs/rhs-1)<tol,(m,n,r,mp.nstr(lhs/rhs-1,10)))
                roots+=1
    print(f'{roots} endpoint determinants nonzero numerically, ratios within 1e-70 of one.')
    print('These finite tests do not certify a universal statement.')

if __name__=='__main__':
    probe()
