"""Exact integer root isolations and tail conditions for the P=3 theorem."""
from math import comb
from fractions import Fraction as F
from range131 import CAP,start,base,EXCEPT,LEAD
from tails import E
from regular import C
from finite import poly,horner
T=[-17433922005,-34093003032,-28410835860,-13162730688,-3710521062,
   -654735312,-71698608,-4633524,-147744,-648,16]
U=[-1274828544,-204073344,-9420624,-92664,1311,5]

def roots():
    assert [-x for x in poly(poly([9,2],[81,36,2]),T)]==LEAD
    assert max(T[:-1])<0<T[-1]
    a=F("130.4606725083155412212563227446434698316913")
    assert horner(T,a)<0<horner(T,a+F(1,10**40))
    # Odd reference is active at K=6 from z=130 onwards.
    A=base.mass(7,3,0)
    assert 8**3*130**7>horner(A,130)**2
    cuts={(5,4,3,1,8):"113.04699615468182409523",
          (5,4,4,0,10):"94.40392682316985836458",
          (5,4,5,0,11):"111.69244135544178552097",
          (6,4,3,1,9):"119.79257100276319714795",
          (6,4,4,0,11):"107.57568741901672422692"}
    assert set(cuts)==EXCEPT
    for key in sorted(cuts):
        p,r,s,e,n=key
        a=base.residual(r,s,n,p,e)
        assert all(x>0 for x in a[:4]) and max(a[4:6])<0 and not any(a[6:])
        if key==(6,4,4,0,11):assert a==[-110*x for x in U]+[0,0]
        z=F(cuts[key])
        assert horner(a,z)>0>horner(a,z+F(1,10**20))
        print(key,cuts[key],flush=True)
    print("PASS five isolated finite thresholds and the degree-10 tail root")

def main():
    assert CAP==131 and C==1000
    roots()
    for p in range(3,65):
        r0=start(p)
        v=F(CAP,p*p)
        w=F(2*CAP,p*(p-1))
        assert r0%2 and 2*w<r0 and 2*v<r0
        for r in [r0,r0+1]:
            B=(p+132)*(E(r,v) if p<64 else v**r)
            assert (12*p*r*(r+1)+2)*B<F(1,C),('long',p,r)
        H=(F(p,2*(p-1))+1/(4*w))*(E(r0,w) if p<64 else w**r0)
        assert 2*p*(r0+1)*(r0+2)*H<F(4,5*C),('short',p)
    assert start(64)==9 and 11*F(262,64*63)<9
    assert 4*(64-2)*comb(64,3)>=4*CAP*64**2
    print("PASS all high-column tails")

if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    main()
