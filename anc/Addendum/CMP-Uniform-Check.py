#!/usr/bin/env python3
"""Replay the numerical comparisons for CMP Paper A (29 December 2026).

Usage: python3 CMP-Uniform-Check.py    (Python 3.10+, standard library)
No external files or network required. Do not use -O.

This combines the two excerpt checks, adds an integer reconstruction of
the rational losses, and checks a few extra identities. Inputs and formulas
come from the paper and the verification archive. The checks establish
arithmetic statements only. They do not run Lean, certify a spectral
reduction, or prove the conclusions that use these bounds.
"""
from fractions import Fraction as F
from math import comb, factorial, prod
if not __debug__:
    raise RuntimeError("Enable assertions")
V = [0,53,100,137,162,174,174,164,147,125,100,74,48,23,0]
for i in range(13):
    assert 1000*(325+2*i)*V[i+1] < 531*325*(V[i]+V[i+2])

def loss(b):
    g, ell = F(17*b,50), (3*b+9)//10
    R = F(67 if b<=30 else 83 if b<=62 else 89,100)
    s = F(1,10) if b<=10 else F(1,2)
    rho = F(9 if b<=10 else 7,2)
    d = g*R
    n = int(d)
    h = b-1-n-ell
    assert h >= 0
    A = prod((3*g+2*s*j)/(3*g+3*j) for j in range(ell))
    B = prod(1+(d-j)/(R*ell) for j in range(n))
    T = max(F(1),rho**h/2)
    H = sum(comb(n,i)*(d-i)**n for i in range(n+1))/factorial(n)
    w = F(1,ell)
    S = (g**3*(w**3+w**2/2)+s*g**2*(w**2+w))/(1-s)
    S += F(22,7)*g*(s/(1-s))**2
    if b>10:
        assert S < 3*b
        S = 3*b
    return S*(A*B*H/T)**2


def cleared_loss(b):
    # Same loss in independent integer operations. Denominators are positive.
    # The numerator/denominator clearing factors are those used in caps.py.
    u = 17*b
    v = 67 if b <= 30 else 83 if b <= 62 else 89
    w = u*v
    p, ell = w//5000, (3*b+9)//10
    h = b-1-p-ell
    assert h >= 0
    nf = sum(comb(p,i)*(w-5000*i)**p for i in range(p+1))
    df = 5000**p*factorial(p)
    na = prod(3*u+(10 if b<=10 else 50)*j for j in range(ell))
    da = prod(3*u+150*j for j in range(ell))
    nb = prod((u+50*ell)*v-5000*j for j in range(p))
    db = (50*ell*v)**p
    nt = max(2**(h+1),(9 if b<=10 else 7)**h)
    dt = 2**(h+1)
    if b <= 10:
        ns = 630*u**3*(ell+2)+126*u**2*50*ell*(ell+1)+44*u*50**2*ell**3
        ds = 2*7*81*(50*ell)**3
    else:
        ns, ds = 3*b, 1
    return ns*(nf*na*nb*dt)**2, ds*(df*da*db*nt)**2

def check_uniform():
    print("Section 4.4: 13 strict trial-vector inequalities passed")
    # Extra arithmetic for the proposed quantitative corollary.
    slacks = [F(531*325*(V[i]+V[i+2]),1000*(325+2*i)*V[i+1])-1
              for i in range(13)]
    assert min(slacks) == F(41,1705000) > F(2,325**2)
    assert slacks.index(min(slacks)) == 8
    print("Minimum relative trial slack at d_m = 325:", min(slacks))
    assert F(10,1)/F(325,2) < F(1,10)
    for a,threshold,r in [(131,F(3,4),67),(99,F(14,25),83),(F(161,2),F(23,50),89)]:
        assert a/F(531*325,1000) > threshold
        assert 1-threshold**2 < F(r,100)**2
    print("Section 5: three spacing comparisons at m = 161 passed")
    for lo,hi,arg,cap in [(2,10,5,790192),(11,30,11,353078),
                           (31,62,32,302187),(63,499,63,500827)]:
        values = {}
        for b in range(lo,hi+1):
            e = loss(b)
            num, den = cleared_loss(b)
            assert den > 0 and e.numerator*den == num*e.denominator, b
            assert 0 < 5*num < 4*den, b
            values[b] = e
        peak = max(values.values())
        assert [b for b,e in values.items() if e==peak] == [arg]
        assert F(cap-1,10**6) < peak <= F(cap,10**6) < F(4,5)
        print(f"b = {lo:3d}..{hi:3d}: peak at b = {arg:2d}, upper bound {cap}/1000000")
    print("Section 7: all 498 rational losses agree with the cleared integers")
    eta500 = (F(93,25)*F(79,50))**303 * F(11,16)**150 * F(2,7)**397
    assert eta500 < F(97,100)**500
    assert 12*F(16,11)*F(7,2)**4 < 2700
    assert 2700*500*F(97,100)**500 < 1 and 501*97 < 500*100
    # Clear both sides of (8.2) without Fraction or logarithms.
    assert (93*79)**303*11**150*2**397*100**500 < (25*50)**303*16**150*7**397*97**500
    assert 2700*500*97**500 < 100**500
    assert 30260*500+200000 <= 30972*500
    print("Section 8: both integer comparisons in (8.2), prefactor and decay passed")

def check_convention():
    # At z=0 compare normalized Bessel series with the Jacobi continued
    # fraction, through (x^2)^12 at selected k. This tests the sign and
    # normalization locally, not the global analytic identity.
    order = 12
    def bessel(j):
        a = [F(1)]
        for i in range(1,order+1):
            a.append(-a[-1]/(2*i*(2*j+1+2*i)))
        return a
    def divide(num,den):
        out = []
        for i in range(order+1):
            out.append((num[i]-sum(den[j]*out[i-j] for j in range(1,i+1)))/den[0])
        return out
    for k in (2,3,4,8,32,81,161,250,500):
        one = [F(1)] + [F(0)]*order
        # Paths returning to the first coordinate in 2*order steps cannot
        # reach a link more than order steps away.
        schur = one
        for j in range(k+order-1,k-1,-1):
            beta2 = F(1,(2*j+1)*(2*j+3))
            schur = divide(one,[F(1)]+[-beta2*c for c in schur[:-1]])
        ratio = divide(bessel(k),bessel(k-1))
        assert ratio == schur and ratio[0] == 1 and all(c>0 for c in ratio)
    print("Equation (4.4) at z = 0: 9 exact Schur/Bessel series agree through x^24")

if __name__ == "__main__":
    check_convention()
    check_uniform()

# Section 9. The finite root grid below is data from RootTable.lean.
def check_finite():
    M,G,K = 10000,31415,10**8
    # Grid entries from RootTable.lean. The two zeros are placeholders.
    C = [
        0,0,57634,69879,81825,93558,105128,116570,127907,139158,
        150334,161447,172504,183512,194477,205402,216292,227150,237978,248780,
        259556,270310,281043,291755,302449,313126,323787,334432,345062,355679,
        366283,376875,387455,398024,408582,419130,429669,440198,450719,461231,
        471735,482231,492719,503200,513674,524142,534603,545058,555506,565949,
        576386,586818,597244,607666,618082,628493,638900,649302,659699,670092,
        680481,690866,701247,711624,721997,732367,742733,753095,763454,773810,
        784162,794511,804857,815200,825540,835877,846211,856542,866871,877196,
        887520,897840,908158,918474,928787,939098,949406,959712,970016,980318,
        990617,1000915,1011210,1021503,1031794,1042084,1052371,1062656,1072940,1083221,
        1093501,1103779,1114055,1124329,1134602,1144873,1155142,1165410,1175676,1185940,
        1196203,1206465,1216725,1226983,1237240,1247495,1257749,1268002,1278253,1288503,
        1298751,1308998,1319244,1329489,1339732,1349974,1360215,1370454,1380692,1390929,
        1401165,1411400,1421633,1431866,1442097,1452327,1462556,1472784,1483011,1493236,
        1503461,1513685,1523907,1534129,1544349,1554569,1564788,1575005,1585222,1595438,
        1605653,1615866,1626079,1636291,1646503,1656713,1666922,1677131,1687338,1697545,
        1707751,
    ]
    assert len(C)==161

    def shoot(n, upper):
        t = C[n]+(2 if upper else -2)
        assert t>0
        row = [0]*30+[10**9,0 if upper else 10**9]
        def coeff(i):
            return M*(2*n+3+2*i)
        for i in reversed(range(30)):
            r = coeff(i)*row[i+1]
            row[i] = max(0,(r+(t-1 if upper else 0))//t-row[i+2])
        if upper:
            assert row[0]==row[31]==0 and row[30]>0
        else:
            assert row[0]>0 and row[30]==row[31] and 2*t<=coeff(30)
        for i in range(30):
            lhs = coeff(i)*row[i+1]
            rhs = t*(row[i]+row[i+2])
            assert (lhs<=rhs if upper else lhs>=rhs)

    def fits(m,b):
        a = m-b
        X,D = C[m]+2,C[m]-C[a]+4
        z = 10 if b<=10 else 2
        v = 67 if b<=30 else 83 if b<=62 else 89
        return (50*D<=G*17*b and z*D<=X and z*D<=2*(2*a+3)*M
                and (10000-v*v)*X**2<=10000*a*(a+1)*M**2)

    for n in range(2,161):
        shoot(n,True)
        shoot(n,False)
    def speed(a,V,H):
        return (H**2-G**2)*V**2 <= H**2*a*(a+1)*M**2

    def gaps(a):
        L = [C[a]-2]
        for _ in range(40):
            lo,hi = G,150001
            while lo+1<hi:
                H = (lo+hi)//2
                if speed(a,L[-1]+H,H):
                    lo = H
                else:
                    hi = H
            assert speed(a,L[-1]+lo,lo)
            L.append(L[-1]+lo)
        return L

    def rnd(x):
        assert x>=0
        return (K*x)//1+1

    def score(p,b,X,Y,L,Q):
        ell = (3*b+9)//10
        h = b-1-p-ell
        assert h>=0 and p+1+ell<=40
        w = [max(G*j,L[p+1+j]-X) for j in range(ell+1)]
        t,c = L[0],w[ell]
        D,v = X-t,t+Y
        assert t>0 and c>0 and 0<2*D<=Y
        Sf = F(D**3*(X*(2*G+c)+2*c*(G+c)),2*t*G*c**3)
        Sr = F(D**3*(G+v),t*G*v**2)
        r = [X-L[i] for i in range(p+1)]
        assert min(r)>0
        total = 0
        for i,u in enumerate(r):
            N = prod(F(u*(c+r[j]),Q*abs(i-j)*c) for j in range(p+1) if j!=i)
            P = prod(F(u*(3*Y+2*z),3*Y*(u+z)) for z in w[:ell])
            A = 1+F(2*(3*Y-2*u)*c,(2*c+3*X)*u)
            B = 1 if h==0 else 1/(A*(2*A-1)**(h-1))
            total += rnd(B*N*P)
        return (rnd(Sf)+rnd(Sr))*total**2

    bounds = {a:gaps(a) for a in range(2,153)}
    rows = {}
    passed = tight = 0
    for m in range(4,161):
        for b in range(2,m//2+1):
            if fits(m,b):
                passed += 1
                continue
            a,X,Y = m-b,C[m]+2,C[m]-2
            assert m<=152
            L = bounds[a]
            n = next(i for i,l in enumerate(L) if l>=X)
            assert 1<=n<=21
            Q = 33600 if speed(a,X,33600) else G
            tight += int(Q==33600)
            rows[m,a,b] = [score(p,b,X,Y,L,Q) for p in range(n)]
            assert max(rows[m,a,b])<K**3
    assert (passed,len(rows),tight)==(3790,2451,2448)
    assert sum(map(len,rows.values()))==17147
    assert rows[4,2,2]==[570746789035143395368320]
    worst = max((v,key,p) for key,row in rows.items() for p,v in enumerate(row))
    assert worst==(990280466770057042817432,(6,3,3),0)
    assert sum(m//2 for m in range(2,161))==6400==159+passed+len(rows)
    assert len(bounds)*40==6040
    print("Section 9: 159 root-bracket tests, 6040 gap tests and 17147 block tests passed")
    print(f"Pairs: 159 cubic (analytical) + {passed} screened + {len(rows)} local = 6400")
    print("Maximum over scanned blocks, including unrealizable blocks:",worst[0],"/",K**3)
    print("All arithmetic checks passed. No Lean build is run by this script.")

if __name__ == "__main__":
    check_finite()
