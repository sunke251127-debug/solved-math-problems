"""Near-minimum bounds by one-dimensional rational curves and exact error accounting."""
from fractions import Fraction as Q
from itertools import accumulate
from medium_jet import P,U,L,H,J,read,M
from edge_jet import plus,diff

DEN=10**26
PRED={
 114:([-27144963008334907399119, 6210741814933424601267707, -161334694219724505568145, -8403988499240253411623, -462833276613005516868, -22507304531991224661, -1104847804673927190, -55182866928109219, -3965632841137590],
      [-171005619098300490463290, 93236669921793965230954142, 1935662924620625449960130, 49410376835029451708615, 1966453631422490148455, 95096658960737766526, 4783498360398653576, 239078842127340756, 16995050616669001]),
 116:([-203245631932665105835402, 6587005752946128633059220, -140963482200446876905647, -6958146273404555492514, -378570435038737599895, -17688296551740230136, -818873655848462103, -38579362442795676, -2568312933846728],
      [-167987772636707708459788, 92798398221445974829686586, 1875635354569509000681685, 44452151683890882485728, 1639353332433909013288, 75343220695517400147, 3601293267354488823, 170630171540570740, 11222976666481519]),
 118:([413582181883895157867159, 6925008709139468073545293, -124336280208796533769243, -5788747164168846184462, -313201795317889766681, -14167503806319179468, -622481966019062785, -27736414613665575, -1720402816638043],
      [221595592622038037402599, 92461044993841482961899654, 1827582848767601759526760, 40504565518987102739077, 1385935761899576843926, 60727487160257981319, 2774744050642335223, 125189444605401269, 7668172508527672]),
}

Z=10**44
LOW=Q(-1,8)
HIGH=Q(3,4)
LAST=381289
W0=Q(P,LAST)
def poly(n):
    return [Q(x,DEN) for x in n]
def curve(k,h=0,c=0):
    x,y=map(poly,PRED[k])
    x[1]+=Q(h)/(P*H)
    y[2]+=Q(c)/(P*P*J)
    return x,y
def horner(f,n,E,x,y):
    # Norm 1 for substitution, 10^-44 absolute coefficient rounding error.
    assert sum(map(abs,x))<Q(1,10)
    assert sum(map(abs,y))<1
    d=8*P*P*9*DEN
    def coord(q):
        v=[int(a*d) for a in q]
        assert len(v)==9 and all(b==a*d for a,b in zip(q,v))
        return v
    X,Y=coord(x),coord(y)
    debit=0
    def step(z,a,h):
        nonlocal debit
        if not z:return h
        r=[0]*(len(z)+8)
        for j,b in enumerate(a):
            if b:
                for i,c in enumerate(z):r[i+j]+=b*c
        r=[v//d for v in r]
        debit+=len(r)
        assert len(r)>=len(h)
        for i,c in enumerate(h):r[i]+=c
        return r
    z=[]
    for i in range(M,-1,-1):
        r=[]
        for j in range(M-i,-1,-1):
            q=[f.get((i,j,h),0)*Z//n for h in range(M-i-j+1)]
            debit+=len(q);r=step(r,Y,q)
        z=step(z,X,r)
    return z,Q(debit,Z)+Q(E,n)

def remove2(z,err):
    # w in [W0,1], divide by w^2; prefixes of the rest suffice
    leak=Q(abs(z[0]),Z)/W0**2+Q(abs(z[1]),Z)/W0+err/W0**2
    q=list(accumulate(z[2:]))
    return Q(min(q),Z)-leak,Q(max(q),Z)+leak
def unit(x,e=17):
    return (x*10**e)//1
def test(k,f,n,E):
    for h,c in [(0,LOW),(Q(-1,2),HIGH),(Q(1,2),HIGH),(-1,HIGH),(1,HIGH)]:
        x,y=curve(k,h,c)
        t=list(y);t[1]-=Q(2400,P)
        assert abs(t[0])+sum(map(abs,t[1:]))<Q(1,20)
        lo,hi=remove2(*horner(f,n,E[0],x,y))
        print(k,h,c,"f/w^2 units 1e-17",unit(lo),-unit(-hi),flush=True)
        if c==LOW:
            G=plus((5,diff(f,0)),(-12,f))
            left,right=remove2(*horner(G,5*n,5*E[1]+12*E[0],x,y))
            q=max(-left,right)
            print("upper tilted derivative", -unit(-q),flush=True)
            assert lo>0 and lo*Q(2,10**9)>4*q*q
        elif abs(h)==1:assert lo>0
        else:assert hi<0
if __name__=="__main__":
    import sys
    for k in map(int,sys.argv[1:]):
        test(k,*read(k))
