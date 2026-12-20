"""Cross-check failures of rounding the affine term against unscaled rows."""
from fractions import Fraction as Q
import edge_switch as edge
from edge_contacts import CENTERS,W
import column_value as col
from critical100 import X0

def fmt(a,s):
    return str(a//s)+'.'+str(a%s).zfill(len(str(s))-1)
def check():
    # Rational enclosures, rounded outwards from verification/tie_jets.txt
    for k,X,b,c,ps in [
       (3,X0,'-0.078189766222721390424189','-0.25896651824511005604',
        [22,90,713,34837,86797,294637,346597,6028073]),
       (114,None,'15.790775780568982997443653','-1110.007723093977600172',
        [383074,1001974,10018754,100098378])]:
        if X is None:
            x=int(Q(CENTERS[k][0])*W)
            X=Q(x-10**14,W),Q(x+10**14,W)
        for p in ps:
            m=X[0]*p+Q(b)
            h=X[1]*p+Q(b)+Q(1,10**24)
            N=int(m)
            assert N<m<h<N+1
            a=m+Q(c)/p
            l=h+(Q(c)+Q(1,10**18))/p
            assert int(a)==int(l)
            left=N+1
            if k==3:
                assert sorted(col.candidates(p))==[N,N+1]
                r=col.value(p,12)
                assert len(r[2])==1
                n=r[2][0]
            else:
                edge.S=10**12
                x,y=edge.local(p,k)
                assert sorted((x[2],y[2]))==[left,left+1]
                n=x[2]
                print('   winning bracket',fmt(x[0],edge.S),fmt(x[1],edge.S),
                      'other bracket',fmt(y[0],edge.S),fmt(y[1],edge.S))
            print('k',k,'P',p,'affine',left+1,'corrected',int(l)+2,'true',n)
            if k==114:
                assert left==int(l)+2==n
    print('PASS exact length comparisons')
if __name__=='__main__':check()
