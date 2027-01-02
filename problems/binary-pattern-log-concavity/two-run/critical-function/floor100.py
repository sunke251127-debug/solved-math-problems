"""Effective ceiling law through 10^100. See 03-rounding.md."""
from floor_cover import close_points,test
from fractions import Fraction as Q
from contact_boxes import refine
from rounding_charts import curves,BASE,DELTA
from column_value import value
from rounding_medium import integers
import sys
def high(k,exponent):
    target=10**exponent
    digits=2*exponent+12
    t,_=curves(k)
    x,y,l,b=refine(digits,k)
    for i,box in [(0,x),(1,b)]:
        assert box[0]<=box[1]
        assert max(t[i][0],box[0])<=min(box[1],t[i][1])
        assert (box[1]-box[0])*target*(target if i==0 else 1)<Q(1,10**7)
        print("column",k,["slope","intercept"][i],"units 1e-"+str(digits),
              box[0]*10**digits//1,-(-box[1]*10**digits//1),flush=True)
    t[0]=x;t[1]=b
    out,n=close_points(BASE[k],target,t,DELTA[k],digits=digits+3)
    print("column",k,"parameter range",BASE[k],"10^"+str(exponent),
          "floor-sum blocks",n,"unresolved by guard test",out,flush=True)
    assert out==([41,90] if k==3 else [])
    if k==3:
        bad=[]
        for p in [*range(9,24),*out]:
            a=tuple(t[0][i]*p+t[1][i]+t[2][i]/p for i in (0,1))
            assert a[0]//1==a[1]//1
            n=value(p,20)[2]
            assert len(n)==1
            if n[0]!=a[0]//1+2:bad.append((p,n[0]))
        print("third column overrides",bad,flush=True)
        assert bad==[(11,17),(22,32)]
if __name__=='__main__':
    exp=int(sys.argv[1]) if len(sys.argv)>1 else 100
    test()
    integers()
    for k in (3,114):high(k,exp)
    print('PASS effective unique rounding through 10^'+str(exp))
