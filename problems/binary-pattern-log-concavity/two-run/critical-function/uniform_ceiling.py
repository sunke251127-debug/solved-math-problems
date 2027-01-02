"""Integer and rational checks for the explicit uniform cutoff in 12-uniform.md."""
from fractions import Fraction as Q
from math import comb
from axis_bridge import exp_pair, invroot, SCALE


def add(*polys):
    n = max(map(len,polys))
    out = [0]*n
    for p in polys:
        for i,x in enumerate(p):
            out[i] += x
    return out


def scale(n,p):
    return [n*x for x in p]


def product(*polys):
    a = [1]
    for b in polys:
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j] += x*y
        a = c
    return a


def translate(f,p,q=1):
    # coefficients of q^degree f((x+p)/q)
    d = len(f)-1
    a = [x*q**(d-i) for i,x in enumerate(f)]
    for i in range(d-1,-1,-1):
        for j in range(i,d):
            a[j] += p*a[j+1]
    return a


def bernstein(f,start,end=None):
    # y = start + (end-start)/(1+t) for a bounded cell
    # y = start + t for a ray
    s = translate(f,start.numerator,start.denominator)
    if end is None:
        return s
    w = (end-start)*start.denominator
    rev = [x*w.numerator**i*w.denominator**(len(f)-1-i)
           for i,x in enumerate(s)]
    return translate(rev[::-1],1)


def check_density54():
    # t=x/(1-x), U_i=sum ell^i t^ell (1+t)^(53-ell), i=0,1,2.
    def binom(n):
        return [comb(n,j) for j in range(n+1)]

    u,v,w = (add(*([0]*l+scale(l**i,binom(53-l)) for l in range(54)))
             for i in range(3))
    assert u == binom(54)[:-1]
    h = add(product(u,u),[0]*52+scale(4*1188000,binom(54)))
    b = add(scale(26,u),scale(-1,v))
    a = add(product([784,55],h),product(b,b))
    d = add(product([56,2],b,u),product(w,u),scale(-1,product(v,v)),product(b,b))
    c = add(product(d,h),scale(-1,product(b,b,u,u)))
    f = add(product(h,u,u,a,a),scale(-1,product(c,c)))
    total = 0

    def interval(l,r,depth):
        nonlocal total
        line = bernstein(f,l,r)
        if min(line)>0:
            total += 1
            return
        if depth==0:
            raise ArithmeticError((l,r))
        center=(l+r)/2
        interval(l,center,depth-1)
        interval(center,r,depth-1)

    assert min(bernstein(f,Q(8)))>0
    interval(Q(0),Q(8),16)
    print("PASS density 54, z = 1188000, degree",len(f)-1,"positive cells",total+1)


def check_density55():
    # Same radial point for z = 1187800, chosen by the exponent 14.068 / 55.
    t=Q("14.068")
    h=t/55
    zl,zh=exp_pair(h)
    el,eh=exp_pair(t)
    g0,g1=h/(zh-1),h/(zl-1)
    omega=g0*(h+g0)
    b=t/2-g1-h+t/(eh-1)
    low,high=t*t*el/(eh-1)**2,t*t*eh/(el-1)**2
    lam=Q(1187800,55**2)
    e0=invroot(1+4*lam*high/g0**2)
    e1=invroot(1+4*lam*low/g1**2)+Q(1,SCALE)
    assert 0<e0<e1<1 and b>0 and omega>high
    M=g1+h+t/2-b*e0
    V=omega+e0*(omega-high)+b*b*e0*(1-e1*e1)
    assert M**2<Q(".99999")*V
    print("PASS density 55, z = 1187800, H < .99999")


def check_constants():
    C, U = 10**18,1187800
    r = Q(1,10**24)
    delta = Q(1,10**35)
    tmin = Q(1,10**12)
    assert 1187800 < 1188000*(1-Q(54,10**8))
    assert 10**20 * delta * 2*10**10 < 1
    assert 2*1187800*tmin**12 < Q(1,10**90)
    assert 10**5 > 1000*54+3
    assert 180*4*U < 9*10**8
    assert 2*10**9*10**8 < C
    assert 4*U*26**2+2 < 10**10
    assert 4*(2*10**6)*Q(1,3000)**2*(1+Q(1,10**6))**2 < 1
    assert 0 < U < 393*55**2
    assert U*1002 < 1000*(2*10**6)
    assert 4*185*250**2*(1+Q(1,10**6))**2 < 7000**2
    assert 57*exp_pair(Q(".003"))[1] < 58
    assert 10**5 > 11*1100
    assert C*r < Q(1,4*10**5)
    assert Q(1,10**59) < r*r/(10**4*(U+1))
    # Inner errors, Gaussian cutoff and the exponential outer-arc remainder.
    C2 = 10**150
    assert 10**65*10**4 + 100/r + 400*10**3*10**138 < C2
    assert C2*8 < delta*10**190
    assert C**2*4 < delta*10**380
    b = 4*10**15*10**380
    assert b+3 < 10**406
    j=10**406
    u=2*j*10**4
    assert 4*10**12*u + 4*10**24*u*u < 10**(1300-430)
    assert Q(5,4)**1300 > 56
    assert exp_pair(Q(2))[1] < 8
    assert 1300*Q(47,48)-1 > 1200
    assert Q(56,1200)*Q(1001,1000) < Q(".047")
    assert Q(999,1000)*(1-Q(".047")) > Q(".95")
    print("PASS uniform saddle, edge and long-word constants")


def check_transforms():
    f=[4,-1,6,3]
    for x in range(7):
        def val(poly,arg):
            return sum(c*arg**i for i,c in enumerate(poly))
        a=Q(3,7)
        b=Q(7,4)
        assert val(translate(f,3,7),x)==7**3*val(f,Q(x+3,7))
        d=(b-a)*a.denominator
        assert val(bernstein(f,a,b),x)==(7*d.denominator*(1+x))**3*val(f,a+(b-a)/(1+x))
    print("PASS integer shift and interval transform")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    check_transforms()
    check_density54()
    check_density55()
    check_constants()
