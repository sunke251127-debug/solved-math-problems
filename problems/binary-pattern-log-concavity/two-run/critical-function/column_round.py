"""Unbounded-p rounding rule, via interval polynomials on 0<=24/p<=1."""
from fractions import Fraction as Q
from critical100 import X0,Y0,local,primary,diff,bounds,times,div,iprod,add,prod,U
from math import comb
from functools import lru_cache
def scale(x,lo=10**36):
    return (int(x[0]*lo//1),int(-(-x[1]*lo//1)))
def mul(x,y):
    out=[[0,0] for i in range(len(x)+len(y)-1)]
    for j,a in enumerate(x):
        for k,b in enumerate(y):
            c,d=iprod(a,b)
            out[j+k][0]+=c;out[j+k][1]+=d
    return out
def strict_pos(rows):
    # convert power to unnormalised Bernstein form, each coefficient positive
    n=len(rows)-1
    m=min(sum(comb(n-i,j-i)*rows[i][0] for i in range(j+1)) for j in range(n+1))
    assert m>0

def check():
    local() # exact isolations of X0 and Y0
    f=primary(4)
    a=div(times(-1,bounds(diff(f,2),X0,Y0)),bounds(diff(f,1),X0,Y0))
    assert Q("9.27")<a[0]<a[1]<Q("9.271")
    d=10**36*7*24**3*2
    def point(u):
        x=Q(u)*d
        assert x.denominator==1
        return (int(x),int(x))
    Z=(0,0)
    def along(h,b,c=0):
        x=[scale(X0,d),point((Q(3,7)+h)/24)]
        y=[scale(Y0,d),scale(times(Q(1,24),a),d),point(Q(b)/24**2),point(Q(c)/24**3)]
        v=[Z,point(Q(1,24))]
        @lru_cache(None)
        def powers(i,j,k):
            if i:return mul(x,powers(i-1,j,k))
            if j:return mul(y,powers(i,j-1,k))
            if k:return mul(v,powers(i,j,k-1))
            return [(1,1)]
        def eval1(p):
            assert max(map(sum,p))<=24
            out=[[0,0] for _ in range(70)]
            for (i,j,k),u in p.items():
                q=u*d**(24-i-j-k)
                for m,t in enumerate(powers(i,j,k)):
                    a,b=iprod((q,q),t);out[m][0]+=a;out[m][1]+=b
            return out
        value=eval1(f)
        assert all(c<=0<=b for c,b in value[:2])
        # Constant and linear terms vanish by f=f_u=f_lambda*a+f_v=0
        if c:
            if abs(h)==Q(1,2):strict_pos([(-y,-x) for x,y in value[2:]])
            else:strict_pos(value[2:])
            print("PASS upper weight h",h)
            return
        p=eval1(add(prod(U,diff(f,0)),prod(-16,f)))
        assert p[0][0]<=0<=p[0][1]
        # 2*10^6*u^18*f-(u*f_u-16*f)^2, all coefficients divided by d^48
        m=mul(p[1:],p[1:])
        n=mul(powers(18,0,0),value[2:])
        for j,(s,t) in enumerate(n):
            m[j]=[2*10**6*s*d**6-m[j][1],2*10**6*t*d**6-m[j][0]]
        for j in range(len(n),len(m)):m[j]=[-m[j][1],-m[j][0]]
        strict_pos(m)
        print("PASS lower weight, additive correction",b)
    for h in [Q(1,2),-Q(1,2),Q(4,7),-Q(4,7)]:along(h,Q("15.5"),90)
    along(0,10)
    assert X0[0]-Q(1,7*24)>Q("1.30") and X0[1]+Q(1,24)<Q("1.46")
    assert Y0[0]-Q("1.10")>Q("0.43")/24
    assert a[1]+Q("15.5")/24+Q(90,24**2)<Q("10.25")
    assert 0<X0[0]-Q(8,7) and X0[1]+Q(8,7)<3
    assert Y0[0]*49+a[0]+10>Q("15.5")+Q(90,24)
    print("PASS two columns of the length grid; integer increments 1 or 2")
if __name__=="__main__":check()
