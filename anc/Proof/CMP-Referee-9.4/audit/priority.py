"""Exact finite checks of the two extra paper arguments in revision 9.2.

Python 3.10+, standard library only. Independent of the Lean proofs.
Use 'python3 audit/priority.py' from the distribution root.
"""
from fractions import Fraction as Q
from math import factorial as fac, comb, prod
from functools import lru_cache
import sys

if not __debug__:
    sys.exit("Run with assertions enabled")

def fall(a, n):
    return prod(range(a-n+1, a+1))

def oddfac(n):
    return prod(range(1,n+1,2))

def det(A):
    # Exact fraction-free elimination with row swaps.
    a = [row[:] for row in A]
    n = len(a)
    sign = d = 1
    for j in range(n-1):
        t = next((k for k in range(j,n) if a[k][j]),None)
        if t is None:
            return 0
        if t != j:
            a[j],a[t] = a[t],a[j]
            sign *= -1
        v = a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                num = v*a[i][k]-a[i][j]*a[j][k]
                assert num % d == 0
                a[i][k] = num//d
        d = v
    return sign*a[-1][-1]

def series_det(columns,r,n):
    # Determinant modulo v^(n+1) of [columns[i+j]] by subset expansion.
    dp = {0:[Q(1)]+[Q(0)]*n}
    for mask in range(1,1<<r):
        i = mask.bit_count()-1
        row = [Q(0)]*(n+1)
        for j in range(r):
            if mask & (1<<j):
                sign = (-1)**(mask>>(j+1)).bit_count()
                a, b = dp[mask^(1<<j)],columns[i+j]
                for h,w in enumerate(a):
                    if w:
                        for k,bk in enumerate(b[:n-h+1]):
                            if bk:
                                row[h+k] += sign*w*bk
        dp[mask] = row
    return dp[(1<<r)-1]

def check_series(m,r,n):
    # Substitute x=-i v. Factor x^(h-i-j) from entry (i,j) on the wave side.
    h,alpha = 2*m+1,m+1-r
    @lru_cache(None)
    def moment(k):
        if k%2:
            return Q(0)
        return sum(Q(2*(-1)**j*comb(alpha,j),k+2*j+1) for j in range(alpha+1))
    wave,mu = [],[]
    for s in range(2*r-1):
        wave.append([Q(0) if k%2 else Q(fall(h+k,s),
                     2**(k//2)*fac(k//2)*oddfac(h+k)) for k in range(n+1)])
        mu.append([moment(k+s)/fac(k) for k in range(n+1)])
    t = series_det(wave,r,n)
    d = series_det(mu,r,n)
    H = [[fall(h,i+j) for j in range(r)] for i in range(r)]
    assert t[0] == Q(det(H),oddfac(h)**r) != 0 and d[0] > 0
    assert all(t[j]*d[0]==d[j]*t[0] for j in range(n+1)),(m,r)

def at_root(m,r,u):
    P=[0,1]
    for k in range(2*r-3):
        P.append((2*m-k)*u*P[-1]-P[-2]-(k*u*P[-3] if k else 0))
    return det([[P[i+j] for j in range(r)] for i in range(r)])

def check_degree(m,r):
    # Recover top coefficient from the highest finite difference at 0.
    h = 2*m+1
    deg = r*(r-2)
    values = [at_root(m,r,u) for u in range(deg+2)]
    if r==3:
        assert values == [4*m*(m-1)*u**3 for u in range(deg+2)]
    for _ in range(deg):
        values = [b-a for a,b in zip(values,values[1:])]
    H = [[fall(h,i+j) for j in range(r)] for i in range(r)]
    top = det(H)*(1-(-1)**(r-1)*comb(h-1,r-1))
    H[0][0] = 0
    assert top == det(H) != 0
    assert values[0] == values[1]
    assert Q(values[0],fac(deg)) == Q(top,h**r),(m,r)

def independent_jets(m):
    # f_m=A sin+B cos. At a root substitute (sin,cos)=(-B,A) up to scale.
    # Test this formal substitution at rational z without presuming sin z = -B.
    def sub(a,b):
        return [(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b)))]
    def deriv(a):
        return [i*a[i] for i in range(1,len(a))]
    def val(a,z):
        return sum(c*z**i for i,c in enumerate(a))
    def advance(a,b,k):
        return sub([(2*k+1)*v for v in b],[0,0]+a)
    a,b,A,B = [1],[0],[1],[0,-1]
    for k in range(1,m):
        a,b,A,B = A,B,advance(a,A,k),advance(b,B,k)
    coeffs = [(A,B)]
    for _ in range(2*m):
        A,B = sub(deriv(A),B),sub(deriv(B),[-c for c in A])
        coeffs.append((A,B))
    for z in (Q(1,3),Q(2),Q(11,5)):
        s,c = -val(coeffs[0][1],z),val(coeffs[0][0],z)
        v = [s*val(A,z)+c*val(B,z) for A,B in coeffs]
        assert not v[0] and v[1]
        for k in range(2*m-1):
            assert z*(v[k+2]+v[k])==(2*m-k)*v[k+1]-k*(v[k-1] if k else 0)

if __name__=="__main__":
    for m in range(8):
        for r in range(1,m+2):
            check_series(m,r,12)
    print("Normalized wave and moment Taylor series agree through degree 12 for 36 pairs, m=0..7.")
    for m in range(1,13):
        independent_jets(m)
        for r in range(2,m+2):
            check_degree(m,r)
    print("Formal jet recurrence agrees with sine and cosine differentiation for m=1..12.")
    print("Leading coefficients agree for 78 pairs, m=1..12. All size-three polynomials agree.")
