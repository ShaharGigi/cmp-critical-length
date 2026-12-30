"""Recompute the printed scalar certificate by successive term ratios."""
from fractions import Fraction as Q
from math import ceil
import csv
def cap(b,forceR=None):
    R=forceR or Q(67 if b<31 else 83 if b<63 else 89,100)
    sig=Q(1,10 if b<=10 else 2)
    g=Q(17,50)*b
    d=R*g
    n=int(d)
    l=ceil(Q(3,10)*b)
    h=b-n-l-1
    assert h>=0
    term=Q(1)
    for k in range(1,n+1): term*=d/k
    F=term
    for k in range(n):
        term*=Q(n-k,k+1)*(1-1/(d-k))**n
        F+=term
    A=B=Q(1)
    for j in reversed(range(n)): B*=1+(g-j/R)/l
    for j in reversed(range(l)): A*=1-(1-2*sig/3)*j/(g+j)
    T=max(Q(1),Q(9 if b<=10 else 7,2)**h/2)
    z=g/l
    S0=(z**3+g*z**2/2+sig*z*(z+g))/(1-sig)+Q(22,7)*g*(sig/(1-sig))**2
    S=S0 if b<11 else Q(3*b)
    assert S0<=S
    return n,l,h,R,S*(A*B*F/T)**2
with open('cap_reference.csv') as f:
    ref=list(csv.reader(f))[1:]
assert len(ref)==498
data={}
for b,row in enumerate(ref,2):
    n,l,h,R,E=cap(b)
    assert list(map(int,row))==[b,n,l,h,100*R,ceil(E*10**6)]
    assert E<Q(4,5)
    data[b]=E
for a,b in ((2,10),(11,30),(31,62),(63,499)):
    k=max(range(a,b+1),key=data.get)
    print(a,b,k,format(float(data[k]),'.12f'))
rate=(Q(93,25)*Q(79,50))**303*Q(11,16)**150*Q(2,7)**397
start=2700*500*Q(97,100)**500
assert rate<Q(97,100)**500 and start<1
print('eta',float(rate)**(1/500),'start',float(start))
for b in range(2,64):
    n,l,h,R,E=cap(b,Q(89,100))
    if E>=1:print('failed uniform R',b,n,l,h,float(E))
