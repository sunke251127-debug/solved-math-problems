"""Exact strict comparison after the first contact up to the high-density regime."""
from fractions import Fraction as Q
from math import factorial,comb
from edge_box import S,Y,dY
from edge_contacts import CENTERS

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def combine(a,b,r,t):
    n=max(len(a),len(b))
    return [r*x+t*y for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b)))]

def certify(k,scale,u):
    # Coefficients of the three continuum rows at u/scale, with
    # common denominator scale**(2*k+4) * (2*k+4)!.
    def row(i):
        m=2*k+4
        a=[]
        for h in range(25):
            n=2*i-1-2*h
            v=sum((-1)**j*comb(i-2*h,j)*(u-scale*(j+h))**n for j in range(25-h))
            assert v>0
            a.append(v*comb(i-h,h)*(factorial(m)//factorial(n))*scale**(m-n))
        return a
    assert u//scale==24
    f,g,h=map(row,(k,k+1,k+2))
    A=[comb(k+1-i,i) for i in range((k+1)//2+1)]
    B=mul(A,A)
    c=(k+1)*(k+3)
    R=combine(B,[0]*(k+1)+[1],c-k-2,(k+2)**2)
    D=combine(mul(R,mul(g,g)),mul(B,mul(f,h)),1,-c)
    # U0=TOP, U1=73. Expand S**N (1+t)**N D((TOP+73t)/(1+t)).
    lo,hi=Y+dY,73*S
    assert (k+2)**3*lo**(k+1)>sum(x*lo**i*S**(k+1-i) for i,x in enumerate(B))
    T=[D[-1]]
    for i in range(1,len(D)):
        T=combine(mul(T,[lo,hi]),[comb(i,j) for j in range(i+1)],1,D[-1-i]*S**i)
    print("interval",Q(lo,S),Q(hi,S),"negative",sum(x<0 for x in T),"of",len(T))
    assert max(T)<0

if __name__=="__main__":
    certify(114,10**10,int(Q(CENTERS[114][0])*10**10))
    print("PASS one fixed length ratio through the density transition")
