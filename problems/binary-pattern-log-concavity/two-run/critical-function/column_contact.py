"""A two-length rule with a uniform finite starting point. Integers only."""
from math import comb
from fractions import Fraction as Q
from critical100 import primary,diff,prod as mult,C,U,V,Z,add
from bernstein_low import bern,split
from collections import defaultdict
from itertools import product

def prod(*args):
    return mult(*(x if isinstance(x,dict) else {(0,0,0):x} for x in args))
def substitute(f,gs):
    # (u,lambda,v) are replaced by three polynomials with rational coefficients.
    from math import lcm
    den=lcm(*(Q(z).denominator for g in gs for z in g.values()))
    d=max(map(sum,f))
    powers=[]
    for i,g in enumerate(gs):
        a=[C]
        g={j:int(den*z) for j,z in g.items()}
        for k in range(max(j[i] for j in f)):a.append(prod(a[-1],g))
        powers.append(a)
    h=defaultdict(int)
    from functools import lru_cache
    @lru_cache(None)
    def term(a,b):return prod(powers[0][a],powers[1][b])
    for (i,j,k),c in f.items():
        mul=c*den**(d-i-j-k)
        for key,value in prod(term(i,j),powers[2][k]).items():h[key]+=value*mul
    return {j:z for j,z in h.items() if z}

def positive(B,depth=0):
    d,p=B
    if all(x>=0 for x in p.values()) and all(p.get(i,0)>0 for i in product(*[(0,j) for j in d])):return 1
    assert depth<22, ("unresolved",d,depth)
    i=[j for j in (0,2,1) if d[j]]
    axis=i[depth%len(i)]
    return sum(positive(split(B,axis,s),depth+1) for s in (0,1))

def test(f,u,l,v,label):
    p=substitute(f,[u,l,v]);assert p
    print(label,"boxes",positive(bern(p)),flush=True)

def line(low,high):
    return add(prod(Q(low),C),prod(Q(high)-Q(low),U))
def check():
    f=primary(4)
    v=prod(Q(1,24),V)
    u=line("1.30","1.46")
    l=add(prod(Q('1.10'),C),prod(Q('9.7'),v),prod(Q('.064'),Z))
    d=diff(f,0);g=diff(f,1);h=diff(f,2)
    cu=add(prod(U,U,diff(d,0)),prod(-32,U,d),prod(16*17,f))
    test(add(cu,prod(-1000000,*[U]*18)),u,l,v,'strong convexity after division by u^16')
    test(add(prod(6200000,*[U]*18),prod(-1,cu)),u,l,v,'upper second derivative')
    test(add(prod(-1,g),prod(-20000,*[U]*16)),u,l,v,'negative lambda derivative')
    test(add(prod(-17,g),prod(-1,h)),u,l,v,'real minimum slope below 17')
    # Below the bottom of the box, or outside its lengths.
    low=add(prod(Q("1.10"),C),prod(Q('9.7'),v))
    cap=add(prod(Q("1.14"),C),prod(Q("10.25"),v))
    test(f,u,prod(Z,low),v,'below')
    for a,b in [('1','1.30'),('1.46','2')]:test(f,line(a,b),prod(Z,cap),v,'outside')
    for h in (-1,1):
        t=add(prod(Q('1.368'),C),prod(Q('0.43')+Q(h,2),v))
        test(prod(-1,f),t,cap,v,'nearest integer at cap')
    assert max(j for i,j,k in f)==6
    for n in [0,1,2,4,5,6]:
        p={(i,0,k):b*(1 if n<=2 else -1) for (i,j,k),b in f.items() if j==n}
        test(p,u,C,v,'Descartes term %d'%n)
    assert Q(6200000,8*20000)<40<2*Q('1.10')*24
    assert Q("1.14")+Q("10.25")/24<Q("1.57")
    print('PASS p>=24 local, r=4 s=3 type I')
if __name__=='__main__':check()
