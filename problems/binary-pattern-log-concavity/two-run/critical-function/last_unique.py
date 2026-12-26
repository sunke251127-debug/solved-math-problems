"""Eventual saturated slope. Isolate the integer maximizer and exclude all long ties."""
from math import comb,prod
from last_space import deltas
from fractions import Fraction as Q
def slope(p,t,x):
    a=comb(x-1,p)
    b=comb(x+t-1,p)
    return Q(4*t*a*b,x*(x+1)*(b-a)**2)
def delta(p,t,x,d=1):
    # sign of C(x/d+1)-C(x/d); degree <=4p+1 after x is affine in t
    a=prod(x-j*d for j in range(1,p+1))
    b=prod(x+(t-j)*d for j in range(1,p+1))
    A=a*x//(x-p*d)
    B=b*(x+t*d)//(x+(t-p)*d)
    return x*A*B*(b-a)**2-(x+2*d)*a*b*(B-A)**2
def fast(p,t,x):
    a=comb(x-1,p)
    b=comb(x+t-1,p)
    A=a*x//(x-p)
    B=b*(x+t)//(x+t-p)
    return x*A*B*(b-a)**2-(x+2)*a*b*(B-A)**2
def winner(p,t):
    assert p>=1 and t>=p+3 and t%2==1
    lo=hi=p+1
    while fast(p,t,hi)>0:hi*=2
    while lo<hi:
        m=(lo+hi)//2
        if fast(p,t,m)>0:lo=m+1
        else:hi=m
    return lo,not fast(p,t,lo)
def good(a):
    d=list(deltas(a))
    return d[0]>0 and min(d)>=0
def large():
    # Lower root bound x_*>5(p+2)t/4+1, t>=p+3
    assert good([2*(p-1)**2*(p-2)*36*100-52*24*p*(Q(5,4)*(p+2)+1)*37 for p in range(20,25)])
    assert Q(1,24)*(Q(4,5))**2<Q(1,36)
    assert (1+Q(2,5*22))/2<Q(52,100)
    assert (2+Q(4,5))**2<8
    print("PASS p>=20, integer-square separation")
def p2():
    def f(x,t):
        return x*x*(x+t)*(2*x+t-3)**2-(x+2)*(x-2)*(x+t-2)*(2*x+t-1)**2
    # cubic in t, leading coefficient 4
    for g in [lambda x:-f(x,5),
              lambda x: -(-2*(x*x-10*x+8)+60),
              lambda x:f(x,Q(x*x,2)-3*x-2),lambda x:-f(x,Q(x*x-1,2)-3*x-2)]:
        assert good([g(x) for x in range(64,73)])
    # Check the first derivative explicitly (at 5, the cubic contribution is 300).
    assert good([-(300-4*x*x*x-20*(x*x-10*x+8)+36*x*x-56*x+20) for x in range(64,70)])
    for x in range(3,64):
        for t in range(5,10001,2):
            assert f(x,t)
        assert good([f(x,10001+j) for j in range(5)])
    print("PASS p=2 cubic all x>=3")
def bracket(p,N,d=10**5):
    l=winner(p,10**8+1)[0]*d//(10**8+1)-10
    h=winner(p,N)[0]*d//N+100
    assert l<h and l*N>(p+2)*d
    assert good([delta(p,t,l*t,d) for t in range(N,N+4*p+4)])
    assert good([-delta(p,t,h*t,d) for t in range(N,N+4*p+4)])
    # continuous maximum strictly between l*t/d and h*t/d+1. Square barrier.
    def UV(t,X):
        return (X+2*d)*(X+(t-p)*d),(X-p*d)*(X+t*d)
    def test(m,t,x):
        u,v=UV(t,x)
        assert u+v>m*d*d
        return (u-v)**2-2*m*(u+v)*d*d+m*m*d**4
    x=winner(p,N)[0]
    z=0
    while test(z+1,N,x*d)>0:z+=1
    assert good([test(z,t,h*t+2*d) for t in range(N,N+6)])
    assert good([-test(z+1,t,l*t-d) for t in range(N,N+6)])
    print("PASS p t0 L H denominator border",p,N,l,h,d,z,flush=True)
    return z
def main():
    large();p2()
    N=4097
    pairs=0
    for p in range(3,20):
        bracket(p,N)
        for t in range((p+3)|1,N,2):
            x,tie=winner(p,t)
            assert not tie and fast(p,t,x)<0 and (x==p+1 or fast(p,t,x-1)>0)
            pairs+=1
    assert winner(1,5)==(4,True) and winner(1,7)==(3,True)
    print("PASS finite pairs",pairs,"only ties in full saturated classification (1,5,4), (1,7,3)")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
