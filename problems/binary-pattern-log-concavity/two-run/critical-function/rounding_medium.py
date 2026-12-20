"""A single rational rounding formula throughout the 116 interval.
The coefficients are trial rationals. The exact signs, not the fit, are the proof.
"""
from fractions import Fraction as Q
from edge_contacts import CENTERS
from medium_jet import make,read,U,H,J,L,P,M
from itertools import accumulate

k=116
x=Q("24.71579675436806733489")
beta=Q("16.77771608997684495")
gamma=Q("-969.851028454894")
fourth=Q("-125570.92196")
fifth=Q(-18400000)
width=1500000
T=[x,beta,gamma,fourth,fifth]
A=[Q(CENTERS[k][1])]+[Q(t,10**26) for t in (
    547672946703427090162715281445,
    29035430642381870914579896158153,
    1804976342138781057100938323121529,
    174602000867648213818621866771528367,
    21049300172802905215875262979406560309,
    2635277458383853445603435779002089315922,
    337057319912508877877687102356503421284390,
    44561035861887213987467252029624151822691203,
    6070295954960318700969135277328570614701977722,
    844438850280890098929600082675505085144093994409,
    119281319876276676512825364100157101792243029163842)]
LO=2624
HI=381288
S=10**54
def horner(f,n,E,X,Y):
    # Outward error budget for composing with exact rational curves of norm <=1.
    assert max(sum(map(abs,X)),sum(map(abs,Y)))<1
    coeff=sum(abs(a) for a in f.values())
    x=[a*S//1 for a in X]
    y=[a*S//1 for a in Y]
    assert max(sum(map(abs,x)),sum(map(abs,y)))<S
    debit=0
    def step(z,b,h):
        nonlocal debit
        if not z:return h
        r=[0]*max(len(h),len(z)+len(b)-1)
        for j,v in enumerate(b):
            if v:
                for i,c in enumerate(z):
                    if c:r[i+j]+=c*v
        debit+=len(r)
        r=[v//S for v in r]
        for i,c in enumerate(h):r[i]+=c
        return r
    z=[]
    for i in range(M,-1,-1):
        r=[]
        for j in range(M-i,-1,-1):
            h=[f.get((i,j,b),0)*S//n for b in range(M-i-j+1)]
            debit+=len(h)
            r=step(r,y,h)
        z=step(z,x,r)
    return z,Q(debit,S)+Q(E[0],n)+Q(coeff*M*(len(X)+len(Y)),S*n)

def trial(f,n,E):
    for j in (0,1):
        for sign in (-1,1):
            ux=T[:];ux[0]-=U[k];ux[1]+=j;ux[4]+=sign*width
            X=[q/(P**i*H) for i,q in enumerate(ux)]
            Y=[q/(P**i*J) for i,q in enumerate(A)]
            Y[0]-=L/J
            b=Y[:];b[1]-=Q(2400,P)
            assert sum(map(abs,b))<Q(1,20)
            assert sum(map(abs,X))<Q(1,10)
            z,err=horner(f,n,E,X,Y)
            w0=Q(P,HI)
            # Constant through quartic leakage over the whole window.
            leak=sum(Q(abs(z[i]),S)/w0**(5-i) for i in range(5))+err/w0**5
            sg=sign*(2*j-1)
            h=sg*z[5]
            a=min(accumulate(sg*v for v in z[5:]))
            margin=Q(a,S)-leak
            print('116 edge',j,sign,'initial',h*10**19//S,'worst prefix',a*10**19//S,
                  'leak',-(-leak*10**19//1),'lower',margin*10**19//1,'units 1e-19',flush=True)
            assert margin>0
def length(p):
    assert LO<=p<=HI
    a=sum(t*10**20//1*p**(4-i) for i,t in enumerate(T))
    return 2+a//(p**3*10**20)

def integers():
    scale=10**20
    a=[t*scale for t in T]
    assert all(q.denominator==1 for q in a)
    i,j,h,e,f=map(int,a)
    near=10**100
    changes=0
    for p in range(LO,HI+1):
        t=((((i*p+j)*p+h)*p+e)*p+f)
        s=p**3*scale
        gap=min(t%s,(-t)%s)
        if gap<near:near=gap;at=p
        changes+=int(t//s!=(t-e*p-f)//s)
    print('116 integer clearance times P^3, lower',near//scale,'at',at,
          'parameters',HI-LO+1,'changed by higher orders',changes,flush=True)
    assert near>width*scale
    assert length(2624)==64872 and length(381288)==9423855
if __name__=='__main__':
    integers()
    trial(*make(k))
    print('PASS exact length rule on the whole 116 interval')
