"""Integer evaluation at every proposed critical length and weight in the finite band.
Seeds can be arbitrary. Run after the uniform shape proof, including its derivative slack.
"""
from pathlib import Path
from math import factorial,comb
from fractions import Fraction as Q
from functools import lru_cache
from sys import argv
from concurrent.futures import ProcessPoolExecutor
@lru_cache(None)
def baseline(k,y):
    j=k+(1-k%2)
    a,b=1,1
    c,d=y.numerator,y.denominator
    # d^{floor(i/2)} * C_i(1,c/d)
    for i in range(2,j+1):a,b=b,b*(1 if i%2 else d)+c*a
    O=Q(j+1,j+2)*(1-Q((j+1)*c**j,d*b*b))
    H=Q(k+1,k+2)
    return min(O,H),O-H
def row(i,l,u,z,M):
    # u and z denote integers with denominators M and M^2.
    assert 0<u//M<i//2 and i-2*(u//M)>0
    a=b=0
    s=i+l
    power=1
    for g in range(u//M+1):
        d=s-2*g
        w=comb(i-g,g)*power
        # the h sum is an alternating partial finite difference
        for h in range(u//M-g+1):
            v=u-(g+h)*M
            term=v**(d-1)*comb(i-2*g,h)
            if h&1:term=-term
            if h==0:x=r=0
            x+=term*v
            r+=term
        a+=w*x
        b+=w*d*r
        power*=z*d*(d-1)
    assert a>0 and b>0
    return a,b
def center(k,t,u,y,M):
    assert u*16>=3*k*M and 128*u<=31*k*M
    z=y*M*M
    assert z.denominator==1
    i=k+(t==0);l=k+(t==2)
    (a,r),(b,s),(c,h)=[row(i+j,l+j,u,z.numerator,M) for j in (-1,0,1)]
    d=i+l
    den=b*b*(d+1)*(d+2);coef=(k+1)*d*(d-1)
    # G = num/den. G_u = du/(den*b).
    num=(k+1)*den-a*c*coef
    du=coef*M*(2*s*a*c-b*(r*c+a*h))
    return num,den,du
def verify(t):
    k,u,z,r,s=t
    y=Q(z,10**9);e=Q(1,10**8)
    m=10**8
    assert k in range(114,384) and 70.125<y-e<y+e<72.875
    assert m//1000<u%m<m-m//1000
    assert (u-m//1000)*16>3*k*m and 128*(u+m//1000)<31*k*m
    A,_,B=[baseline(k,y+h) for h in (-e,0,e)]
    odd=k<134 or k%2
    assert all(w[1]<0 if odd else w[1]>0 for w in (A,B))
    num,den,du=center(k,0,u,y,m)
    D=baseline(k,y)[0]
    assert abs(num*D.denominator-D.numerator*den)*2*10**11<den*D.denominator
    # bound derivative by an equivalent cross-product with the central row
    b=row(k+1,k,u,z*10**7,m)[0]
    assert abs(du)*2*10**9<den*b
    for t,v in [(1,r),(2,s)]:
        n,d,g=center(k,t,v,Q(583,8),10**4)
        b=row(k,k+(t==2),v,7287500000,10**4)[0]
        assert (n*(k+2)-d*(k+1))*10000>d*(k+2)
        assert abs(g)*10**6<d*b
    return k,z
def gap(a,b,ref):
    s=Q(1,10**9)
    y=Q(ref,10**9)
    return baseline(a,y)[0]-baseline(b,y)[0]
def main(jobs):
    seeds=[list(map(int,w.split())) for w in Path(__file__).with_name("frontier_seeds.txt").read_text().splitlines()]
    assert [w[0] for w in seeds]==list(range(114,385))
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        z={}
        for k,x in pool.map(verify,reversed(seeds[:-1])):
            z[k]=x
            print("contact",k,x,"odd" if k<134 or k%2 else "flat",flush=True)
    assert max(z.values())+10<71992*10**6
    missed=[]
    for k in range(114,383):
        if z[k]>z[k+1]:missed.append(k)
    assert missed==list(range(115,140,2))
    for K in range(114,384):
        winner=K+int(K in missed)
        assert all(z[j]-z[winner]>20 for j in range(K,384) if j!=winner)
    # At a single cutoff K, earlier self-contacts of larger columns do not intervene.
    # The decline of G is < 1/400 and D may only decline. Allow the error in
    # the ordinate of 1e-8 on each side and the change in the reference.
    count=0
    for K in range(114,384):
        for k in range(K+1,384):
            if z[k]-z[K]>20:continue
            count+=1
            assert z[k]<z[K]-20
            assert gap(k,K,z[k])-Q(1,10**10)>Q(z[K]-z[k]+20,400*10**9)
    print("PASS order through k=383; next even for",missed)
    print("PASS cross-comparisons",count)
    print("PASS strong convexity gives contact within 1e-3 by 1e-8, and other directions excluded")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main(int(argv[1]) if len(argv)>1 else 4)
