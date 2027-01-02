"""Three-letter model. Coefficientwise tail estimates on the first three length layers and low odd scores."""
from math import comb
from fractions import Fraction as Q
from last_space import deltas
def residual(m,e,d):
    s=2*m+1+d
    left=[comb(m+j,2*j)*comb(s+e+1-j,e+2-j) for j in range(min(m,e+2)+1)]
    mid=[comb(m+1+j,2*j+1)*comb(s+e-j,e-j) for j in range(min(m,e)+1)]
    right=[comb(m+1+j,2*j)*comb(s+e-j,e-1-j) for j in range(min(m+1,e-1)+1)]
    def conv(u,v,q):return sum(u[j]*v[q-j] for j in range(max(0,q+1-len(v)),min(q+1,len(u))))
    return [conv(mid,mid,q-1)-conv(left,right,q) for q in range(1,2*max(m,e)+2)]
def prove():
    count=0
    for d in range(2):
        for e in range(1,4):
            data=[residual(m,e,d)[:2*e+1] for m in range(4*e+3)]
            for col in zip(*data):
                assert min(deltas(list(col)))>=0
                assert col[-1]>0
                count+=1
        for m in range(22):
            s=2*m+1+d
            data=[residual(m,e,d)[:2*m+1] for e in range(1,2*s+2)]
            for col in zip(*data):
                assert min(deltas(list(col)))>=0
                assert col[-1]>0
                count+=1
    assert Q(16,25)*(1+Q(4,46))==Q(2,3)*(1+Q(2,46))
    print("PASS lower coefficients by finite differences",count)
    # Further samples, not needed for the all-weight estimate.
    ntests=0
    for m in [22,23,24,30,45,58]:
        for e in [4,5,6,15,40,80]:
            for d in [0,1]:
                assert min(residual(m,e,d))>=0
                ntests+=1
    print("PASS direct extra coefficient samples",ntests)
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    prove()
