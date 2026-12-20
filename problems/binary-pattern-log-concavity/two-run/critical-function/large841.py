"""Use the unbounded parameter charts with updated integer weight bound."""
import large354 as R
from math import comb
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    R.CAP=841
    R.P=240
    R.configure()
    assert R.P==240 and R.part.base.CAP==841
    assert 4*(R.P-2)*comb(R.P,3)>=4*R.CAP*R.P**2
    for m,odd,mark in [(2,0,False),(3,0,False),(2,0,True),(2,1,True)]:
        R.group(m,odd,mark)
    for i in range(2,8):
        for e in (0,1):R.small(i,e)
    print("PASS p>=240 integer cones at 841")
