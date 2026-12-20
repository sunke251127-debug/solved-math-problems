"""Exact finite-length comparison at two adjacent p, for two nearby lengths per column."""
from math import comb
from fractions import Fraction as Q
from edge_contacts import CENTERS
from lattice100 import fixed
PARAMS={
 114:("5502.595167109608685393","16.290775780568982997","299646.238985326534947726","2.119799182250870586"),
 116:("5476.729467034270901627","17.277716089976844950","290353.796914249933369520","2.038038275103105114"),
}
S=10**6
def coefficients(n,p,i):
    N=n-1
    out=[]
    for j in range(min(i//2,N//p)+1):
        c=0
        for b in (0,1):
            h=i-b-2*j
            if h<0:continue
            d=h+i-1
            c+=comb(i-b-j,j)*sum((-1)**a*comb(h,a)*comb(N-(a+j)*p,d)
                    for a in range(min(h,N//p-j)+1))
        assert c>=0
        out.append(c)
    return out
def weighted(q,z):
    # value and Euler derivative, scaled by S to degree len(q)-1
    a=b=0
    scale=1
    for i in range(len(q)-1,-1,-1):
        c=q[i]*scale
        a=a*z+c
        b=b*z+i*c
        scale*=S
    return a,b
def parts(p,k,n):
    i=k+1
    b=[comb(i-j,j)*p**(i-2*j) for j in range(i//2+1)]
    rows=[coefficients(n,p,h) for h in [i-1,i,i+1]]
    assert len(set(map(len,rows)))==1
    c=(k+1)*(k+3)
    def sides(z):
        (x,r),(y,s),(w,t)=[weighted(h,z) for h in rows]
        u,h=weighted(b,z)
        j=S**(i-2*(len(b)-1))
        a=u*u*j; da=2*u*h*j
        v=z**i
        assert (k+2)**3*v>a
        d=(c-k-2)*a+(k+2)**2*v
        dd=(c-k-2)*da+(k+2)**2*i*v
        return d*y*y-c*a*x*w,dd*y*y+2*d*y*s,c*(da*x*w+a*r*w+a*x*t)
    return sides
def local(p,k):
    u,l=map(Q,CENTERS[k])
    a,t,b,e=map(Q,PARAMS[k])
    base=int(S*(l*p*p+a*p+b))
    q=u*p+t
    N=q//1
    ans=[]
    for n in [N+1,N+2]:
        sides=parts(p,k,n)
        lo,hi=base-1000*S,base+1000*S
        left,right=sides(lo),sides(hi)
        assert left[0]>0>right[0]
        # positive coefficient sums make both derivative components increasing
        assert right[1]<left[2]
        while hi-lo>1:
            m=(hi+lo)//2
            if sides(m)[0]>0:lo=m
            else:hi=m
        ans.append((lo,hi,n,k))
    x,y=sorted(ans)
    assert x[1]<y[0]
    return x,y
if __name__=="__main__":
    for p in (381288,381289):
        rows=sorted([a for k in PARAMS for a in local(p,k)])
        for lo,hi,n,k in rows:
            print(p,k,n,fixed(Q(lo,S)),fixed(Q(hi,S)))
        x,y,w,v=rows
        assert x[3]==(116 if p==381288 else 114)
        assert x[1]<y[0] and y[1]<w[0] and w[1]<v[0]
        assert x[3]==y[3] and w[3]==v[3] and y[3]!=w[3]
    print("PASS exact neighboring comparisons")
