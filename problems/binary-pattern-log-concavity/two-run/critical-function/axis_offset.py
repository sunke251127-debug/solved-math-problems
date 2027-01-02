"""First forbidden short intervals for the subsystem p>=55 with 2<=P<=54."""
from fractions import Fraction as F
from pathlib import Path


def reference(m,a,b):
    # d=b^j C_j, w is the same sum with its monomer count.
    c,d,u,w=1,b,0,b
    ab=a*b
    for _ in range(2,m):
        c,d,u,w=d,b*d+ab*c,w,b*(w+d)+ab*u
    scale=10**18
    num=m*m*ab**(m-1)
    den=(m+1)*d*d
    t=num*scale//den
    s=num*w*scale//(den*d)
    return F(m,m+1)-F(t+1,scale),F(m,m+1)-F(t,scale),F(s,scale),F(s+1,scale)


def inspect(P,k,z,points):
    m=k+1+(k%2==0)
    d,D,s,S=reference(m,z,P*P)
    assert F(".06")<s<S<F(".26")
    assert 70*58**2<z<810*55**2
    lo,hi,grad,a={},{},{},{}
    for p in range(55,59):
        assert 70*z < k*k*p*p
        l,r,u,v,c,_=points.pop((P,k,p,z))
        lo[p],hi[p]=l-D,r-d
        grad[p]=max(abs(u+s),abs(v+S))
        a[p]=c
    if lo[56]>0:
        assert a[58]>0
        margin=min(lo[p]-grad[p]**2/F(".30") for p in lo)
        assert margin>F("7e-8"),(P,k,float(margin))
        return 0
    if hi[55]<F("-.00014"):
        return 2
    assert hi[55]<F(".000075") and hi[56]<F("-4e-6") and a[58]>F(".005")
    for p in (55,57,58):
        t=(grad[p]+F(".00022"))/F(".21")
        assert lo[p]-hi[56]>F("2.2e-7")+F(".06")*F(abs(p-56),min(p,56))*t
    return 1


def verify(lines):
    points={}
    for row in lines:
        f=row.split()
        assert f[0::2][:2]==["offset","center"] and len(f)==12
        key=tuple(map(int,[f[1],*f[3:6]]))
        assert key not in points
        a=list(map(F,f[6:]))
        assert all(l<r for l,r in zip(a[::2],a[1::2]))
        points[key]=a
    table={(P,parity):[] for P in range(2,55) for parity in [0,1]}
    counts=[0,0,0]
    for row in Path(__file__).with_name("two_offset_cuts.txt").read_text(encoding="utf8").splitlines():
        P,k,z,_,_,_,_=map(int,row.split())
        assert k>=232
        state=inspect(P,k,z,points)
        table[P,k%2].append((k,state))
        counts[state]+=1
    assert not points
    print("PASS offset rows by class",*counts,"lower margin > 7e-8")
    print("P first_even first_odd")
    for P in range(2,55):
        first=[]
        for parity in [0,1]:
            a=table[P,parity]
            assert a[0][1]==0 and a[-1][1]==2
            assert all(y[0]==x[0]+2 and x[1]<=y[1] for x,y in zip(a,a[1:]))
            first.append(next(k for k,state in a if state))
        print(P,*first)
    print("PASS 53 offset thresholds in each parity")
