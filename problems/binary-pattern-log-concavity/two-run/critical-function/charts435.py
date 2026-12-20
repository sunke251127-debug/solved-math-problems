"""All p>=16, low columns not included in range435."""
import range131 as base
CAP=435
def configure():
    base.CAP=CAP
    base.init()
from finite import CASES,transform,comb,horner,sign,residual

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
        for x in range(15):
            for j,a in enumerate(transform([at(16+y,x) for y in range(D+1)])):
                assert sign(a),('strip',r,s,e,q,x,j)
            count+=D+1
    def one(x,y):
        return at(16+y,x) if last else at(16+x+y,15+x)
    rows=[transform([one(x,y) for x in range(D+1-y)]) for y in range(D+1)]
    for i in range(D+1):
        for j,a in enumerate(transform([v[i] for v in rows[:D+1-i]])):
            assert sign(a),('cone',r,s,e,q,i,j)
    return (count+comb(D+2,2))*2*r

def charts():
    configure()
    assert base.base.CAP==CAP
    c=[chart(r,r-sh+d,e,q) for e,sh,d in CASES for r in range(1+sh,9) for q in range(r+2)]
    print('Charts',len(c),sum(c),flush=True)


if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    charts()
