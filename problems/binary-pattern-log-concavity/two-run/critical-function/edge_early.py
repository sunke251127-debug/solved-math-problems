"""Independent finite-count isolations for two competing columns at p=2623,2624."""
from edge_switch import S,parts
from fractions import Fraction as Q

DATA=[
    (2623,116,64847,497209206),
    (2623,118,65960,497209200),
    (2624,116,64872,497582684),
    (2624,118,65985,497582705)
]
def isolate(p,k,n,z):
    side=parts(p,k,n)
    l=(z-100)*S;r=(z+100)*S
    a,b=side(l),side(r)
    assert a[0]>0>b[0]
    for i in range(l,r,20*S):
        assert side(i+20*S)[1]<side(i)[2]
    while r>l+1:
        m=(l+r)//2
        f=side(m)[0]
        assert f
        if f>0:l=m
        else:r=m
    return l,r
def check():
    pick={}
    for p,k,n,z in DATA:
        tmp=sorted((*isolate(p,k,n+j,z),n+j) for j in range(-2,3))
        assert tmp[0][2]==n and tmp[0][1]<tmp[1][0]
        print(p,k,n,"root in micro-units",*tmp[0][:2],"next in five",*tmp[1])
        pick[p,k]=tmp[0]
    for p in (2623,2624):
        a,b=pick[p,116],pick[p,118]
        lo,hi=a[0]-b[1],a[1]-b[0]
        print(p,"difference in micro-units",lo,hi)
        assert ((5*S<lo<hi<6*S) if p==2623 else (-21*S<lo<hi<-20*S))
    print("PASS finite witnesses at 2623 and 2624")
if __name__=="__main__":check()
