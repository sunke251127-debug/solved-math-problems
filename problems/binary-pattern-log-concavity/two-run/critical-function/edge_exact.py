"""Contact switch for two whole cylinders and all p>=381288.
No unrounded numerical inputs are assumed. Run with Python assertions.
"""
from edge_jet import *
from edge_contacts import check as isolate
from edge_switch import PARAMS,local

P=381288
C3={114:20068000,116:18054000}
ORD=10**35
LOW=Q(-1,8)
HIGH=Q(3,4)
def conv(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,h in enumerate(a):
        if h:
            for j,t in enumerate(b):
                if t:z[i+j]+=h*t
    return z
def powers(a):
    r=[[1]]
    for i in range(M):r.append(conv(r[-1],a))
    return r
def sub(q,err,x,y,skip):
    # each input polynomial has l1 norm <1, and is known to l1 error 10^-20
    # (including the truncation to denominator ORD). Everything after that is exact.
    X,Y=([int(v*ORD) for v in t] for t in (x,y))
    assert max(sum(map(abs,a)) for a in (X,Y))<=ORD-ORD//100
    px,py=powers(X),powers(Y)
    p=[ORD**i for i in range(M+1)]
    z=[0]*(3*M+1)
    for (i,j,w),h in q.items():
        t=conv(px[i],py[j])
        a=h*p[M-i-j]
        for b,c in enumerate(t):
            z[b+w]+=a*c
    # interval hull of all coefficients from skip on, after factoring w^skip
    # use 0<=w<=1, so the leading coefficient is retained as is
    u=Q(err)+Q(norm(q)*M,10**20)
    return (Q(z[skip]+sum(min(0,b) for b in z[skip+1:]),p[M])-u,
            Q(z[skip]+sum(max(0,b) for b in z[skip+1:]),p[M])+u)

def translated(q,c):
    # box centered at (c/2,0,0), radii 1/2,1,1. extra common denominator 2^M
    out={}
    for (i,j,k),b in q.items():
        for h in range(i+1):
            index=h,j,k
            out[index]=out.get(index,0)+b*comb(i,h)*c**(i-h)*2**(M-i)
    return out
def check(k):
    u,l=map(Q,CENTERS[k])
    a,t,b,e0=map(Q,PARAMS[k])
    A,T,B,E=isolate(k)
    for q,r in [(A,a),(B,b),(T,t),(E,e0)]:
        assert r<=q[0]<=q[1]<=r+Q(1,10**18)
    x,y=center(k)
    assert y-J<70121*D//1000 and y+J>70151*D//1000
    assert V*P>=D
    f,m,err=jet(k,x,y)
    fx=diff(f,0);fy=diff(f,1);fxx=diff(fx,0)
    g=plus((100,fx),(-26,f))
    h=plus((10000,fxx),(-5200,fx),(26**2,f))
    assert -2*fy[O]-norm(fy)-err(1)>Q(m,10**7)
    assert 2*h[O]-norm(h)-20000*err(2)>Q(4*10000*m,10**9)
    # extend the convexity/monotonicity information to |x|<=5
    for i in range(-9,10,2):
        hh=translated(h,i);ll=translated(fy,i)
        assert -2*ll[O]-norm(ll)>err(1,5)*2**M,i
        assert 2*hh[O]-norm(hh)>20000*err(2,5)*2**M,i
    print("PASS extended cylinder, radius 0.05")
    # u,l are within 2*10^-38 of the isolated roots. The only
    # other parameter errors are from A,T,B, each at most 10^-18.
    for d in [H,J]:
        assert Q(2*D,d*10**38)+Q(V+1,d*10**18)+Q(4,ORD)<Q(1,10**20)
    for h0,c0 in [(0,LOW),(-1,HIGH),(1,HIGH),(Q(1,2),HIGH),(-Q(1,2),HIGH)]:
        xr=[(D*u-x)/H,(t+h0)*V/H]
        yr=[(D*l-y)/J,a*V/J,(b+c0)*V**2/(D*J),Q(C3[k]*V**3,D**2*J)]
        # both constant and first-order coefficients vanish exactly
        lo,hi=sub(f,err(0),xr,yr,2)
        print('offset',h0,c0,'F/w^2 in units 1e-21',lo*10**21//m,-(-hi*10**21//m))
        if c0==LOW:
            dl,dh=sub(g,200*err(1),xr,yr,2)
            q=max(-dl,dh)/100
            print('tilted derivative upper in units 1e-20',-(-q*10**20//m))
            # e^(-0.26 x) is between 1/2 and 2. min >= f(c)-f'(c)^2/(2 inf f'').
            assert lo>0 and lo*Q(2*m,10**9)>4*q**2
        elif abs(h0)==1:assert lo>0
        else:assert hi<0
    # the comparison cylinder includes all values from the two brackets;
    # also the simple common cap on lambda.
    assert l-Q(2,10**38)>Q(7013,100)
    cap=Q(70136152374,10**9)
    lhi=l+Q(2,10**38)
    rem=a+1+Q(b+2,P)+Q(C3[k],P*P)
    assert lhi+rem/P<Q(70151,1000)
    if k==114:
        assert lhi<cap and rem<5505 and cap+Q(5505,P)<Q(70151,1000)
    # Strict separation from previous cutoffs.
    w=k-1
    def ref(j,t):
        A=sum(comb(j-i,i)*t**i for i in range(j//2+1))
        return Q(j+1,j+2)*(1-(j+1)*t**j/A**2)
    assert ref(w,Q(70121,1000)) < ref(k+1,Q(70151,1000))
    # The value for this column is strictly increasing with p.
    assert 2*(l-1)*P+(a-1)>HIGH-LOW+Q(C3[k],P)
    print("PASS contact",k)

def cross():
    # interval for W116-W114 after bounding the constant terms separately
    def parts(k):
        u,l=map(Q,CENTERS[k])
        a,t,b,e=map(Q,PARAMS[k])
        return l,a,b,C3[k]
    d,a,b,c=[v-u for u,v in zip(parts(114),parts(116))]
    e=Q(1,10**17);e0=Q(1,10**36)
    def bounds(p):
        v=d*p*p+a*p+b+Q(c,p)
        r=e0*p*p+e*(p+1)+HIGH-LOW
        return v-r,v+r
    for p in (P,P+1):
        lo,hi=bounds(p)
        print('p',p,'difference bounded by',lo*100//1,-(-hi*100//1),'units 0.01')
        if p==P:assert hi<0
        else:assert lo>0
        kk=116 if p==P else 114
        best,other=local(p,kk)
        u=Q(CENTERS[kk][0])
        t=Q(PARAMS[kk][1])
        assert p*u+t-(p*u+t)//1>Q(1,10**8)
        assert p*u+t-(p*u+t)//1<1-Q(1,10**8)
        assert best[1]<other[0]
        for lo1,hi1,n,k in (best,other):
            assert Q(70121,1000)<Q(lo1,10**6*p*p)<Q(hi1,10**6*p*p)<Q(70151,1000)
            assert abs((n-1)*D-p*center(k)[0])<p*H
        # membership among the only two possible lengths
        assert best[2] in ((p*u+t)//1+1,(p*u+t)//1+2)
        print("earlier length",best[2],"k",kk,"weight bracket units 1e-6",best[0],best[1])
    assert d>e0 and c<0 and 2*(d-e0)*P+a-e>25
    print('PASS all p >=',P+1,'for the two local branches')
if __name__=='__main__':
    for k in CENTERS:check(k)
    cross()
