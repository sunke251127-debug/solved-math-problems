"""End-to-end checks with an independent raw-row implementation. Standard library."""
from fractions import Fraction as Q
from zeta_value import solve,interval
from finite import row,mass,choose
from literal354 import literal
from critical import sign
from rounding_medium import length
def homogeneous(a,z,d):
    while a and not a[-1]:a.pop()
    assert a and len(a)-1<=d
    u=z.numerator;v=z.denominator
    w=1;t=0
    for b in reversed(a):
        t=t*u+w*b;w*=v
    return t*v**(d+1-len(a))

def check(which,P,res,d):
    p,k=res.p,res.k
    assert res.hi-res.lo<=Q(1,10**d)
    lower,upper=res.lo,res.hi
    lo,hi=map(Q,interval(lower,upper,d))
    assert 0<lo<=lower<upper<=hi and hi-lo<=Q(2,10**d)
    if not res.finite:
        assert res.direction=='IV' and k%2==1
        assert sign(p,k+1,lower)>0>=sign(p,k+1,upper)
        return
    assert res.direction in ('I','III')
    one=int(res.direction=='I')
    r=k+one
    for n in res.lengths:
        a=[row(r+i,k+i,n-one,p,one) for i in (-1,0,1)]
        if which=='col':
            b=[mass(r+i,p,one) for i in (-1,0,1)]
        else:
            assert k%2==0
            ref=P if which=='env' else p
            c=mass(k+1,ref,0)
        def error(z):
            m=max(i for q in a for i,coeff in enumerate(q) if coeff)
            x,y,t=[homogeneous(q[:],z,m) for q in a]
            if which=='col':
                l,h,j=[homogeneous(q[:],z,(r+1)//2) for q in b]
                return k*l*j*y*y-(k+1)*h*h*x*t
            j=k+1
            g=homogeneous(c[:],z,k//2)**2*z.denominator
            v=z.numerator**j
            assert (k+2)**3*v>g
            return (k+1)*(k+3)*g*(y*y-x*t)-(k+2)*(g-(k+2)*v)*y*y
        assert error(lower)>0>=error(upper),(P,which,n)
    choose.cache_clear()
    if 2624<=P<=381288 and which!='col':assert res.lengths==(length(P),)

def main():
    for p in range(5,9):
        literal(p,4,14 if p==8 else p+5,0)
    literal(5,6,14,0)
    cases=[*range(1,73),73,74,83,84,90,95,96,100,114,160,199,250,251,
           682,898,899,900,1000,1331,1332,2622,2623,2624,2625,2929,3000,6000,90000,
           381287,381288,381289,381290,383074,476569,10**6,100098378,10**14,10**15,
           10**41,10**100]
    d=12
    tested=0
    qs=set()
    for p in cases:
        r,s,t=[solve(p,m,d) for m in ('col','all','env')]
        if p<3:assert r==s==t
        else:assert r.hi<s.lo
        if p==4 or 34<=p<=55:assert s.hi<t.lo
        else:assert s==t
        for m,v in zip(('col','all','env'),(r,s,t)):
            if (m=='col',v) not in qs:
                check(m,p,v,d);tested+=1
                qs.add((m=='col',v))
        if p in [1,2,3,4,5,6,7,8,9,33,34,35,54,55,56,57,72,73,250,251,899,2622,
                 2623,2624,381288,381289,383074,10**14,10**15,10**41,10**100]:
            print('P',p,'env',*interval(t.lo,t.hi,d),t.direction,t.p,t.k,*t.lengths,flush=True)
    print('PASS',len(cases),'starting parameters,',tested,'separate bracket checks')
if __name__=='__main__':main()
