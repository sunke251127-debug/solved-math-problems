"""The three critical weights at any integer cutoff P.
Standard library. Report rigorous enclosing decimal endpoints and all winning lengths.
Usage: python -B -S zeta_value.py 1 2 4 34 35 56 2623 381289 --digits 12
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from argparse import ArgumentParser
import json
import column_value as cv
from critical import critical
from window_upper import table,rows
from medium_curves import PRED,DEN
from medium_jet import U,L,J,H
import edge_contacts as ec
from contact_boxes import refine

def floor(t):return t//1
def ceil(t):return -(-t//1)
def decimal(z,d):
    if z<0:return '-'+decimal(-z,d)
    h=10**d
    return str(z//h)+(('.'+str(z%h).zfill(d)) if d else '')
def interval(lo,hi,d):
    return decimal(floor(lo*10**d),d),decimal(ceil(hi*10**d),d)

@dataclass(frozen=True)
class Result:
    lo:F
    hi:F
    direction:str
    p:int
    k:int
    lengths:tuple
    @property
    def finite(self):return bool(self.lengths)
    def data(self,d):
        return dict(bracket=interval(self.lo,self.hi,d),direction=self.direction,p=self.p,k=self.k,
                    n=list(self.lengths) if self.finite else "infinity")

def scaled(q,a,b):
    # b^deg q(a/b)
    v=0;w=1
    for x in reversed(q):
        v=v*a+x*w;w*=b
    return v

def mass(p,i):
    return [comb(i-g,g)*p**(i-2*g) for g in range(i//2+1)]
def third(p,n,i):
    # III, eps=0. Pad to i//2+1 for polynomial arithmetic.
    return [comb(i-g,g)*sum((-1)**a*comb(i-2*g,a)*comb(n-(a+g)*p,2*i-2*g)
               for a in range(min(i-2*g,n//p-g)+1))
            for g in range(i//2+1)]
def submul(a,b):
    return cv.norm([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                    for i in range(max(len(a),len(b)))])
def small(p,column):
    n,k=({5:(10,4),6:(11,4),7:(12,4),8:(14,4)} if column else
         {5:(14,6),6:(11,4),7:(12,4)})[p]
    x,y,t=[third(p,n,i) for i in (k-1,k,k+1)]
    m=cv.pmul
    if column:
        a,b,c=[mass(p,i) for i in (k-1,k,k+1)]
        poly=submul(m([k],a,c,y,y),m([k+1],b,b,x,t))
    else:
        i=k+1
        B=m(mass(p,i),mass(p,i))
        d=(k+1)*(k+3)
        poly=submul(m([v*(d-k-2) for v in B]+[(k+2)**2],y,y),m([d],B,x,t))
    assert poly[0]>0>poly[-1]
    return n,k,poly

def small_result(p,column,digits):
    n,k,poly=small(p,column)
    lo=F(0);hi=F(841)
    assert cv.poly_at(poly,hi)<0
    while (hi-lo)*10**(digits+2)>1:
        m=(lo+hi)/2
        if cv.poly_at(poly,m)>0:lo=m
        else:hi=m
    return Result(lo,hi,"III",p,k,(n,))

@lru_cache(None)
def lookup():
    return {r[0]:r for r in table()}

def middle(p,k):
    def val(a):return sum(F(x,DEN)*F(2623,p)**i for i,x in enumerate(a))
    a,b=PRED[k]
    t=p*(U[k]+H*val(a))
    z=p*p*(L+J*val(b))
    return (floor(t)+1,ceil(t)+1),z-F(1,8),z+F(3,4)

def last(p,k=114):
    assert p>=381289 and k in (114,116)
    def bracket(value):return F(value),F(value)+F(1,10**18)
    t=bracket("16.290775780568982997" if k==114 else "17.277716089976844950")
    b=bracket("299646.238985326534947726" if k==114 else "290353.796914249933369520")
    if p<=10**14:
        x,y=(F(s) for s in ec.CENTERS[k])
        X=x-F(2,10**38),x+F(2,10**38)
        Y=y-F(2,10**49),y+F(2,10**49)
        a=bracket("5502.595167109608685393" if k==114 else "5476.729467034270901627")
    else:
        X,Y,a,_=refine(2*len(str(p))+8,k)
    ns=tuple(range(floor(p*X[0]+t[0])+1,ceil(p*X[1]+t[1])+2))
    z=[Y[i]*p*p+a[i]*p+b[i]+F(20068000 if k==114 else 18054054,p) for i in range(2)]
    lo=F(floor(1000*(z[0]-F(1,8))),1000)
    hi=F(ceil(1000*(z[1]+F(3,4))),1000)
    assert 1<=len(ns)<=3 and hi-lo<1
    assert F('70.13')*p*p<lo<hi<F('70.151')*p*p
    assert all(abs(F(n-1,p)-F('24.291972855036991' if k==114 else '24.715796754368067'))<F(1,20) for n in ns)
    return ns,lo,hi

class Residual:
    def __init__(self,P,p,k,n):
        self.n=n
        self.k=k
        self.M=mass(P,k+1)
        self.X,self.Y,self.Z=[rows(n,p,i) for i in range(k,k+3)]
    def eval(self,z):
        a,b=z.numerator,z.denominator
        c=(self.k+1)*(self.k+3)
        x,y,t=(scaled(f,a,b) for f in (self.X,self.Y,self.Z))
        f=b*scaled(self.M,a,b)**2
        s=a**(self.k+1)
        assert (self.k+2)**3*s>f
        return ((c-self.k-2)*f+(self.k+2)**2*s)*y*y-c*f*x*t
    def poly(self):
        m=cv.pmul
        c=(self.k+1)*(self.k+3)
        a=m(self.M,self.M)
        return submul(m([(c-self.k-2)*x for x in a]+[(self.k+2)**2],self.Y,self.Y),
                      m([c],a,self.X,self.Z))
def same_root(r,s,lo,hi):
    # On this chart roots are simple and each factor has at most one.
    a,b=r.poly(),s.poly()
    while b:
        while len(a)>=len(b):
            u=a[-1];h=b[-1];j=len(a)-len(b)
            a=cv.norm([h*x-(u*b[i-j] if i>=j else 0) for i,x in enumerate(a)])
        a,b=b,a
    return cv.poly_at(a,lo)*cv.poly_at(a,hi)<=0

def finite(P,digits,branch=None):
    if branch is not None:
        assert P>=2623 and (branch in (114,116) or (branch==118 and P<=381289))
    if P<=2622:
        _,p,k,n,i=lookup()[P]
        ns=(n,);lo=F(i,10**5);hi=F(i+1,10**5)
    else:
        p=P
        k=branch or (118 if P==2623 else 116 if P<=381288 else 114)
        ns,lo,hi=middle(p,k) if p<=381288 else last(p,k)
    r=[Residual(P,p,k,n) for n in sorted(set(ns))]
    assert all(v.eval(lo)>0 for v in r)
    r=[v for v in r if v.eval(hi)<=0]
    assert r and len(r)<=3
    # At most two lengths have a root in the medium bracket. In the
    # large bracket ns may have a third member only near an integer.
    checked=False;tied=False
    while (hi-lo)*10**(digits+2)>1 or (len(r)>1 and not tied):
        t=(lo+hi)/2
        win=[v for v in r if v.eval(t)<=0]
        if win:hi=t;r=win
        else:lo=t
        if len(r)==2 and not checked and (hi-lo)*10**35<1:
            tied=same_root(*r,lo,hi)
            checked=True
    assert all(v.eval(lo)>0>=v.eval(hi) for v in r)
    return Result(lo,hi,"I",p,k,tuple(v.n for v in r))

@lru_cache(None)
def solve(P,which='env',digits=10):
    if P<1 or digits<0:raise ValueError("P must be positive; digits nonnegative")
    if which=='all':
        return solve(5 if P==4 else 56 if 34<=P<=55 else P,'env',digits)
    if which=='col':
        if P>=9:
            l,h,ns=cv.value(P,digits+2)
            return Result(l,h,'I',P,3,tuple(ns))
        if P>=3:return small_result(max(5,P),True,digits)
    elif which!='env':raise ValueError(which)
    if P<=4 or 8<=P<=34:
        k,(l,h)=critical(P,digits+3)
        return Result(l,h,'IV',P,k,())
    if P<=7:return small_result(P,False,digits)
    return finite(P,digits)

def main():
    cmd=ArgumentParser(description=__doc__)
    cmd.add_argument("P",type=int,nargs='+')
    cmd.add_argument("--digits",type=int,default=10)
    cmd.add_argument("--which",choices=['env','all','col','each'],default='each')
    cmd.add_argument("--json",action="store_true")
    a=cmd.parse_args()
    for p in a.P:
        for which in (['env','all','col'] if a.which=='each' else [a.which]):
            q=solve(p,which,a.digits);r=q.data(a.digits)
            r.update(P=p,endpoint=which,included=(which!='col' or p<3))
            if a.json:print(json.dumps(r),flush=True)
            else:
                s,t=r['bracket']
                n=','.join(map(str,q.lengths)) if q.lengths else 'infinity'
                print(f'P={p} {which:3} [{s}, {t}] {q.direction} p={q.p} k={q.k} n={n} '
                      +('closed' if r['included'] else 'open'),flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
