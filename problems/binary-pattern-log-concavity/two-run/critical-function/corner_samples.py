"""Integer cross-check at z=Lambda*p^2, two predicted neighboring columns.
Checks the indicated centers only; no claim to an effective asymptotic cutoff.
"""
from fractions import Fraction as Q
from math import comb

kappa=Q("0.05914740360485105064")
shift=Q("4.52283053034759269")
eta=Q("0.21131420851554285938")
a=Q("1.24181288585299738")
b=Q("0.15291552080996532")
lo=728685842409245855736066
D=10**22
assert 72*D<lo<73*D
def center(p,k):
    n=int(eta*p*k+a*k+b*p+Q(1,2))
    N=n-1
    m=N//p
    l=lo*p**2;h=(lo+1)*p**2
    def row(i):
        left=right=0;power=1
        for j in range(m,-1,-1):
            u=0
            for r in range(2):
                s=i-r-2*j;d=s+i-1
                assert s>=0
                c=sum((-1)**t*comb(s,t)*comb(N-(t+j)*p,d) for t in range(min(s,m-j)+1))
                u+=comb(i-r-j,j)*c
            assert u>=0
            left=left*l+u*power
            right=right*h+u*power
            power*=D
        return left,right
    (x,X),(y,Y),(w,W)=map(row,(k,k+1,k+2))
    g0=Q((k+1)*(y*y-X*W),y*y)
    g1=Q((k+1)*(Y*Y-x*w),Y*Y)
    j=k+(k%2==0)
    q=Q(k+1,k+2)
    u=Q(j+1,j+2)
    z=Q(h,D)
    C=sum(comb(j-t,t)*z**t*p**(j-2*t) for t in range(j//2+1))
    d0=min(q,u*(1-(j+1)*z**j/C**2))
    ans=(int(g0>q)-int(g1<d0))
    print(p,k,n,ans,"G-D lies between",float(g0-q),float(g1-d0),flush=True)
    return ans

if __name__=="__main__":
    for p in [3500,4500,6000]:
        k=int(kappa*p+shift)
        assert center(p,k)==-1
        assert center(p,k+1)==1
