"""All flat-centre obstructions at every weight. Integer polynomial certificates."""
from math import comb
from finite import CASES,residual,transform,diff,row

def ok(vals):
    f=diff(vals)
    return f[0]>0 and min(f)>=0

def score_one():
    # r=1 is the only case allowing a constant central polynomial for every n.
    for e,rho,d in CASES[:3]:
        s=1+d
        for p in [1,2]:
            a=1+s-e
            T=max(2*p,a)
            raw=[residual(1,s,n,p,e) for n in range(a,T+2*s+1)]
            assert all(v[0]>0 and min(v)>=0 for v in raw[:T-a+1])
            assert all(min(v)>=0 for v in transform(raw[T-a:]))
        deg=4+2*s
        for q in range(3):
            def at(u,v):
                p=3+v if q==2 else 1+u+v
                N=q*p+u
                w=residual(1,s,N,p,e)
                if p>=3 and N>=1+s-e:assert w[0]>0
                return w
            rows=[transform([at(u,v) for u in range(deg+1-v)]) for v in range(deg+1)]
            for i in range(deg+1):
                assert all(min(w)>=0 for w in transform([r[i] for r in rows[:deg+1-i]])),(s,e,q,i)
    print("PASS r=1 at every weight")

def vals(p,P,k,idx,l,relax=False):
    e,rho,d0=CASES[idx]
    m=2*k+rho+d0
    d=p-4+l
    r=k+rho
    j=k+1-k%2
    h=max(0,r-2-e)
    if l:h=h*(m-3-e)+e*max(0,r-2)
    A=P*P*(k+1)*h*d*(d-1)
    B=(m+1)*(m+2)*comb(m+d,d)
    u,v=(1,1) if relax else (d*(d-1),(d+1)*(d+2))
    T=(m+1)*(m+2)*v*(j+2)
    F=(k+1)*(j+2)*((m+1)*(m+2)*v-m*(m-1)*u)-(j+1)*(m+1)*(m+2)*v
    return 4*B-(j+2)*A,12*F*B-(j-1)*(j+3)*A*T

def large_p():
    for i in range(4):
        e,h,t=CASES[i]
        for l in [0,1]:
            for k in range(2,10):
                m=2*k+h+t
                for label in [0,1]:
                    # Low k, fixed m. The two expressions have degrees at most m+2 in p.
                    f=lambda p: vals(p,p,k,i,l)[label]
                    assert min(f(p) for p in range(8,16))>0
                    assert ok([f(16+j) for j in range(m+3)]),(i,l,k,label)
            for k0 in [10,11]:
                for label in [0,1]:
                    # k>=10. Apply the monotone bound at p=8 and discard d(d-1)/((d+1)(d+2)).
                    assert ok([vals(8,8,k0+2*j,i,l,True)[label] for j in range(13)]),(i,l,k0,label)
    print("PASS p>=8 all scores, orientations, whole weight axis")

# Directions are in the order IV, III, II, I of finite.CASES.
TAIL={3:[(36,43),(24,31),(34,41),(36,43)],
      4:[(8,9),(6,7),(8,9),(8,9)],
      5:[(6,5),(4,5),(6,7),(6,5)]}
FINITE={(6,5,1):[6],(6,6,0):[6,7,8,9,10,12],(6,6,1):list(range(4,15)),
        (6,6,2):list(range(6,13)),(6,6,3):[4,6,7,8,9,10,12],(7,7,1):[4,6]}
def fail(p,P,k,i,l):
    if l==0:return False
    if p==5 and P in TAIL:return k>=TAIL[P][i][k%2]
    return k in FINITE.get((p,P,i),[])

def small_p():
    total=0
    for p in range(5,8):
        for P in range(1,p+1):
            for i in range(4):
                for l in [0,1]:
                    if p-4+l<2:continue
                    for k in range(2,48):
                        a,b=vals(p,P,k,i,l)
                        assert (a<0 if fail(p,P,k,i,l) else a>0 and b>0),(p,P,k,i,l,a,b)
                        total+=1
                    for k in [48,49]:
                        neg=fail(p,P,k,i,l)
                        v=[vals(p,P,k+2*t,i,l) for t in range(13)]
                        assert ok([-a if neg else a for a,b in v]),(p,P,k,i,l,"leading")
                        if not neg:assert ok([b for a,b in v]),(p,P,k,i,l,"next")
                        total+=1
    print("PASS p=5,6,7 failure list",total,"conditions including all tails")

def spot():
    cnt=0
    for p in range(5,13):
        for k in range(2,19):
            for i,(e,h,t) in enumerate(CASES):
                r=k+h;s=k+t
                if r==2 and e:continue
                m=r+s
                for l in [0,1]:
                    n=m+p-4+l
                    h0=max(0,r-2-e)
                    hits=h0 if not l else h0*(m-3-e)+e*max(0,r-2)
                    for j in [-1,0,1]:
                        a=row(r+j,s+j,n-e,p,e)+[0,0]
                        assert a[0]==comb(n,m+2*j) and a[1]==(hits if j==-1 else 0)
                        assert not any(a[2:])
                        cnt+=1
    print("PASS formula cross-check",cnt)
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    score_one();large_p();small_p();spot()
