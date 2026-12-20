"""Wide box for the three branch problem. Integer interval certificates."""
from fractions import Fraction as Q
from sys import argv
from medium_jet import U,L
import motion_box as m
from math import comb
from itertools import accumulate

def tilted(a,err,*axes,at=None):
    for i in axes:a=m.e.diff(a,i)
    # y=2400*V*w + t/20, w>=0, |x|,|t|,w<=1
    z={}
    b=m.V*2400
    assert 0<b<1-Q(1,20)
    for (i,j,h),val in a.items():
        for q in range(j+1):
            p=i if at is None else 0,q,h+j-q
            z[p]=z.get(p,0)+val*(1 if at is None else at**i)*comb(j,q)*b**(j-q)/20**q
    radii=[Q(0)]*(m.ORDER+1)
    for (i,j,h),v in z.items():
        if i+j:radii[h]+=abs(v)
    f=Q(1)
    for i in axes:f*=m.SCALES[i]
    lower=min(accumulate(z.get((0,0,h),0)-r for h,r in enumerate(radii)))
    upper=max(accumulate(z.get((0,0,h),0)+r for h,r in enumerate(radii)))
    return (Q(lower,m.S)-err[len(axes)])/f,(Q(upper,m.S)+err[len(axes)])/f

def extra(k,poly,err):
    for name,ax in [("G",()),("Gu",(0,)),("Gl",(1,)),("Gv",(2,)),("Guu",(0,0)),("Gul",(0,1)),("Guv",(0,2))]:
        m.out("tilted "+name,*tilted(poly,err,*ax))
    for x in [-1,1]:m.out("tilted Gu(%d)"%x,*tilted(poly,err,0,at=x))
    for ax,a,b in [((1,),"-0.00185","-0.00155"),((2,),"8","10"),
                   ((0,0),"0.006","0.008"),((0,1),"0.000125","0.0002")]:
        l,r=m.bound(poly,err,*ax)
        assert Q(a)<l<=r<Q(b),(k,ax,l,r)
    print("PASS unshifted derivative box",k,flush=True)

def run(k):
    m.DEG=28
    m.ORDER=19
    m.R=16
    m.H,m.J,m.V=m.SCALES=(Q('0.040'),Q('2.25'),Q('0.000382'))
    assert (m.V>=Q(1,2623) and L-m.J<=Q("70.125") and L+m.J>=Q("72.2683"))
    return extra(k,*m.check(k,(U[k],L)))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    for k in map(int,argv[1:] or ("114","116","118")):run(k)
