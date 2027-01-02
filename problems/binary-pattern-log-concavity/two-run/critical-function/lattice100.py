"""Integer checks from the original four counting formulas for the new asymptotics.
The script brackets the roots in the predicted two lengths. It does not certify
an explicit first P from which the asymptotic theorem holds.
"""
from fractions import Fraction as Q
from math import comb
from critical100 import primary

def row(p,n,i,b):
    # Type I, N=n-1, one optional single in W. z=b/den.
    N=n-1
    x=b.numerator
    den=b.denominator
    A=M=0
    for e in (0,1):
        for j in range((i-e)//2+1):
            w=comb(i-e-j,j)*x**j*den**(i//2-j)
            h=i-e-2*j
            A+=w*p**h
            for a in range(h+1):
                t=N-(a+j)*p
                if t>=h+i-1:M+=w*(-1)**a*comb(h,a)*comb(t,h+i-1)
    return A,M
def gap(p,n,z):
    (a,x),(b,y),(c,w)=[row(p,n,i,z) for i in (3,4,5)]
    return 3*a*c*y*y-4*b*b*x*w

def root(p,n):
    lo=Q(113*p*p,100)
    hi=Q(114*p*p,100)
    if gap(p,n,lo)<=0 or gap(p,n,hi)>=0:return None
    while hi-lo>Q(1,10**8*p):
        t=(lo+hi)/2
        if gap(p,n,t)>0:lo=t
        else:hi=t
    return lo,hi
def fixed(x,d=6):
    q=(2*x*10**d+1)//2
    return ('-' if q<0 else '')+str(abs(q)//10**d)+'.'+str(abs(q)%10**d).zfill(d)
def main():
    A=Q("1.139452745735051823172953562712205823083360710846828369737943")
    B=Q("9.2705401716719846634311559")
    C=Q("11.4328627741545082661036857")
    T=Q("1.367571208608418776927119196070637595922604723125122298793864")
    D=Q("0.4218102337772786095758115")
    E=Q("14.2425370090208336209954104")
    print("p n z_local estimate p*(z_local-estimate)")
    f=primary(4)
    for p in (10**5,10**6,10**7,10**8,10**9,10**10):
        h=T*p+D
        P=h//1
        N=min((P,P+1),key=lambda j:abs(j-h))
        approx=A*p*p+B*p+C+E*(h-N)**2
        a=[(root(p,n),n) for n in (P+1,P+2)]
        assert all(v for v,n in a)
        ((lo,hi),n),(other,m)=sorted(a)
        assert hi<other[0] and n==N+1
        assert abs((lo-approx)*p)<200 and abs((hi-approx)*p)<200
        for b in lo,hi:
            z=b/p**2
            t=Q(n-1,p)
            v=Q(1,p)
            w=sum(x*t**i*z**j*v**k for (i,j,k),x in f.items())
            assert (w>0)==(b==lo)
        print(p,n,fixed(lo),fixed(approx),fixed(p*((lo+hi)/2-approx),3))
if __name__=="__main__":main()
