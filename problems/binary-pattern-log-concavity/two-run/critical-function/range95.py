"""Low rows for 3<=p, up to the first short-string obstruction."""
from fractions import Fraction as F
import finite as f
from finite import CASES, horner, residual, transform, sign, comb, poly, basis

CAP=95
R0=[0,0,0,109,75,57,47,39,33,29,27,23,21,21,19,17,17,15,15,15,13,13,13,13]+[11]*7
def start(p):
    return R0[p] if p<len(R0) else 9
S=[-55078125,-12828125,-875625,-14275,171,1]

def configure():
    f.CAP=CAP
    f.basis.cache_clear()

def fixed(p,r,s,e):
    lo=s+r-e
    T=max(lo,p*(r+1))
    finite=[residual(r,s,n,p,e) for n in range(lo,T)]
    tail=transform([residual(r,s,n,p,e) for n in range(T,T+2*s+1)])
    assert not any(tail[-1])
    for i,v in enumerate(finite+tail):
        if (p,r,s,e,i+lo)==(5,4,4,0,10):
            assert list(v)==[-50*x for x in S]+[0,0]
        else:
            assert sign(v),(p,r,s,e,i-len(finite))
            if i<=len(finite):
                assert v[0]>0 and horner(v,CAP)>0,(p,r,s,e,i)
    return (len(finite)+len(tail))*2*r

def test(p):
    configure()
    total=0
    for r in range(1 if p<=5 else 9,start(p)):
        for e,sh,d in CASES:
            if r>sh:total+=fixed(p,r,r-sh+d,e)
        if r%10==0:print('row',p,r,total,flush=True)
    print('Fixed',p,start(p),total,flush=True)
    return total

def chart(r,s,e,q):
    D=4*r+2*s
    count=0
    last=q==r+1
    def at(p,x):
        n=p*q+x
        a=residual(r,s,n,p,e)
        if n>=r+s-e:
            assert a[0]>0 and horner(a,CAP)>0,(p,r,s,e,n)
        return a
    if not last:
        for x in range(5):
            for j,a in enumerate(transform([at(6+y,x) for y in range(D+1)])):
                assert sign(a),('strip',r,s,e,q,x,j)
            count+=D+1
    def one(x,y):
        return at(6+y,x) if last else at(6+x+y,5+x)
    rows=[transform([one(x,y) for x in range(D+1-y)]) for y in range(D+1)]
    for i in range(D+1):
        for j,a in enumerate(transform([v[i] for v in rows[:D+1-i]])):
            assert sign(a),('cone',r,s,e,q,i,j)
    return (count+comb(D+2,2))*2*r

def charts():
    configure()
    c=[chart(r,r-sh+d,e,q) for e,sh,d in CASES for r in range(1+sh,9) for q in range(r+2)]
    print('Charts',len(c),sum(c),flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    from sys import argv
    assert horner(S,94)<0<horner(S,95)
    if len(argv)==1:charts()
    for p in (map(int,argv[1:]) if len(argv)>1 else range(3,len(R0))):test(p)
