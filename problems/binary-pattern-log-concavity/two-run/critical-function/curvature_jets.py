"""Third-order local expansion along u=x+(y+h)v. Outward interval arithmetic."""
from fractions import Fraction as Q
from math import isqrt
from edge_contacts import CENTERS,scale,add,mul,div,point
from critical100 import Y0,X0
from tie_jets import D,Z,quotient,times,composition,fdiff,equation

def coeffs(k):
    F=equation(k);H=fdiff(F)
    A=F[0,1,0]
    B=H[1,0,0]
    b=quotient(scale(-1,F[0,0,1]),A)
    beta=quotient(scale(-1,add(H[0,0,1],times(H[0,1,0],b))),B)
    def un(a):return tuple(Q(t,D) for t in a)
    def line(h):
        u=[Z,add(beta,point(int((h+Q(1,2))*D)))]
        y=[Z,b]
        for j in [2,3]:
            y.append(quotient(scale(-1,composition(F,u,y,j)),A))
        return un(y[2]),un(y[3])
    c,t=line(0)
    e,q=line(1)
    ee,qq=line(-1)
    h,r=line(Q(1,2));hh,rr=line(Q(-1,2))
    E=sub(e,c)
    # R(g)=t+L g+F g^2+J g^3
    Fc=sub(scale(Q(1,2),add(q,qq)),t)
    Jc=scale(Q(4,3),sub(scale(Q(1,2),sub(q,qq)),sub(r,rr)))
    Lc=sub(scale(Q(1,2),sub(q,qq)),Jc)
    gamma=div(scale(-1,add(Lc,scale(Q(1,4),Jc))),scale(2,E))
    if k==3:
        s=sub(X0,point(1));a=Y0
    else:
        x,y=map(Q,CENTERS[k])
        s=add(point(x-24),(-Q(2,10**38),Q(2,10**38)))
        a=add(point(y),(-Q(2,10**49),Q(2,10**49)))
    return s,a,un(b),c,E,t,Fc,Jc,Lc,gamma

def sub(a,b):return add(a,scale(-1,b))
def root(t):
    d=10**24
    return Q(isqrt(t[0]*d*d//1),d),Q(isqrt(t[1]*d*d//1)+1,d)
def show(n,v):
    assert v[1]-v[0]<Q(1,10**10), (n,float(v[0]),float(v[1]-v[0]))
    print(n,v[0]*10**10//1,-(-v[1]*10**10//1),'times 1e-10',flush=True)
def run(k):
    print('score',k,flush=True)
    co=coeffs(k)
    s,a,b,c,E,t,F,J,L,gamma=co
    for n,v in zip(('s','a','b','c','E','d','F','J','L','gamma'),co):show(n,v)
    o=point(1);half=point(Q(1,2));two=point(2)
    h=sub(half,s);ss=mul(s,s);z=mul(s,sub(o,s))
    e=div(E,a);b=div(b,a);u=div(F,a);j=div(J,a)
    v=sub(u,mul(b,e))
    lo=sub(two,scale(2,mul(e,ss)))
    hi=add(two,scale(2,mul(e,z)))
    show('log lower',lo);show('log upper',hi)
    con=scale(2,add(b,mul(v,ss)))
    sl=add(scale(8,mul(s,e)),scale(6,mul(j,ss)))
    logseam=scale(2,sub(b,mul(v,z)))
    assert min(con[0],sub(con,mul(h,sl))[0],add(con,mul(h,sl))[0])>0
    if k==114:
        assert logseam[0]>156 and -1111<gamma[0]<gamma[1]<-1110
        assert Q(1,2)*root(add(scale(4,root(point(1111))),o))[1]+Q(1,4)<7
    else:
        assert -1<gamma[0]<gamma[1]<0
        assert Q(1,2)*root(point(5))[1]+Q(1,4)<Q(3,2)
    show('log center',con)
    show('log left edge',sub(con,mul(h,sl)))
    show('log right edge',add(con,mul(h,sl)))
    show('log seam',scale(2,sub(b,mul(v,z))))
    show('curvature minimum',scale(2,sub(a,mul(E,z))))
    show('curvature maximum',scale(2,add(a,mul(E,ss))))
    show('negative density raw',scale(2,sub(z,div(a,E))))
    show('negative density normalized',scale(2,z))
    for sign in (-1,1):
        r=scale(Q(1,2),add(o,scale(sign,root(add(o,scale(8,mul(e,z)))))))
        seam=sub(mul(mul(sub(r,o),sub(r,two)),b),scale(2,mul(u,z)))
        if sign<0:assert seam[0]>0
        else:
            assert div(seam,scale(2,e))[1]<(-38 if k==114 else -2)
        show('ordinary convex exponent',sub(two,r))
        show('ordinary convex seam',seam)
        show('seam / 2e',div(seam,scale(2,e)))
        u0=sub(o,scale(8,mul(e,ss)))
        if u0[0]>0:
            rr=scale(Q(1,2),add(o,scale(sign,root(u0))))
            con=add(mul(mul(sub(rr,o),sub(rr,two)),b),scale(2,mul(u,ss)))
            sl=add(scale(4,mul(mul(sub(two,rr),e),s)),scale(6,mul(j,ss)))
            assert k==114 and min(con[0],sub(con,mul(h,sl))[0],add(con,mul(h,sl))[0])>0
            show('ordinary concave exponent',sub(two,rr))
            show('ordinary center',con)
            show('ordinary left edge',sub(con,mul(h,sl)))
            show('ordinary right edge',add(con,mul(h,sl)))
        else:assert k==3 and u0[1]<0
if __name__=='__main__':
    for k in (3,114):run(k)
    print('PASS all endpoint signs and approximation margins')
