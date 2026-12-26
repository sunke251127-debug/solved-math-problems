"""Exact comparisons among the last possible global winners."""
from math import comb
from fractions import Fraction as Q
from last_unique import slope,winner,good
from last_space import flat,formula
from last_value import solve
def main():
    # P=3: x=t is enough. k=j-1 or k=j.
    for b in (2,3):
        def f(t):
            k=t-b
            a,h=flat(5,k)
            u,v=comb(t-1,3),comb(2*t-1,3)
            return 4*t*u*v*h-t*(t+1)*(u-v)**2*a
        assert good([f(t) for t in range(27,45)])
    print("PASS P=3 saturated beats V5 whenever V5 contributes")
    # P=4,5: take z=1+t/x>1. z+1+1/z+1/z^2>18/5
    z=Q(3,2)
    assert 5*z**3-13*z**2+5*z+5-Q(1,4)**2/8>0 and 4/Q(18,5)**2<Q(5,16)
    assert good([16*t*flat(5,t-2)[0]-5*flat(5,t-2)[1] for t in range(11,19)])
    x,tie=winner(4,9)
    assert x==79 and not tie and slope(4,9,x)<Q(*flat(5,7))
    print("PASS P=4,5,V5 leading slope beats saturated on the indicated tail")
    # P=6,7 plus finite low scores 4,5. Check all leading slopes that might contribute.
    for P in (4,5,6,7):
        for K in range(4,16):
            j=K+1-K%2
            u=Q(4,P*P*(j+2)) if j<=P else slope(P,j+2,winner(P,j+2)[0])
            b=solve(P,K)
            if b.family=="III":
                assert b.rate>u
                print("flat",P,K,b.p,b.k,b.n,b.rate)
            else:assert u==b.rate
            for p in range(max(P,5),8):
                for k in range(K,max(15,K+1)):
                    for d in range(4):
                        for a in range(int(p==5),2):
                            w=formula(p,k,0,d,a)
                            if (p,k,d,a)==(b.p,b.k,2,1) and b.family=="III":assert w==b.rate
                            else:assert w<b.rate
    # The two slope ties in P=1 are decided by the constant term.
    def second(k,n):
        def row(i):
            m=i//2
            return [comb(i-u,u)*comb(n-i+u,i+1) if u>=0 else 0 for u in (m,m-1)]
        (x,X),(y,Y),(h,H)=map(row,range(k-1,k+2))
        return (k+1)*(1-Q((x*H+h*X)*y-2*x*h*Y,y**3))
    for k,n,coeffs in [(3,9,(Q(523,175),Q(69,25))),(5,11,(Q(67,14),Q(13,3)))]:
        assert (second(k,n),second(k,n+1))==coeffs
        assert coeffs[0]>coeffs[1] and solve(1,k).n==n+1
    print("PASS subleading tie comparisons at p=1")
    # Direct formula for the top-degree coefficient in the four saturated cases.
    for p in range(1,14):
        for j in range(1,21,2):
            for x in range(p+1,p+25):
                for k,d,e in ((j,1,0),(j,0,0),(j,0,1),(j-1,0,1)):
                    if k==0:continue
                    s=k+d;t=s+1
                    l=x+s;m=(j-1)//2
                    A=(m+1)*sum(comb(l-i,s) for i in range(1,p+1))+e*comb(l,s)
                    exact=Q((k+1)*comb(l,s-1)*comb(l-p,s+1),A*A)
                    c=Q((k+1)*s,(m+1)**2*4)*slope(p,t,x)
                    assert (exact<c if e else exact==c)
                    assert exact<Q(4,(j+2)*p*p) if j<=p else exact<=slope(p,j+2,winner(p,j+2)[0])
    print("PASS literal top coefficient checks")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
