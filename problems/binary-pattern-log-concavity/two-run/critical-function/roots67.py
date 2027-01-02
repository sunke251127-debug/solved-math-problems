"""Exact short witnesses and root isolation for the sixth and seventh cutoffs."""
from math import comb
from fractions import Fraction as Q
from range435 import E6
from range841 import E7
from finite import row,horner
from range354 import margin
from tails354 import odd,isolate

def test(p,a,pol,scale,lower):
    n=p+5
    start=[row(k,k,n,p,0) for k in [3,4,5]]
    assert start==[[comb(n,6),10],[comb(n,8),0,0],[comb(n,10),0,0]]
    m=margin(p,4,4,0,n,p)
    assert m==[-scale*x for x in pol]+[0]*(len(m)-len(pol))
    isolate(pol,lower)
    def val(z):
        return 5*(1-Q((comb(n,6)+10*z)*comb(n,10),comb(n,8)**2))
    assert odd(p,3,a)<val(a+1)<odd(p,5,a+1)<odd(p,5,a)<val(a)<0
    print("p",p,"n",n,"triple",start,"at cap",a+1,"G",val(a+1),"D",odd(p,5,a+1))
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    test(6,434,E6,53460,"43484453367823991358372690283642961196311050264833701")
    test(7,840,E7,165,"84033048100968568253558784924265692554957298028025240")
    print("PASS two quintics and cutoff comparisons")
