"""Rational checks of the relative order, ranges, and changes with p of three candidates."""
from math import comb
from fractions import Fraction as Q
from medium_curves import P,U,L,H,J,LAST,PRED,curve,LOW,HIGH,W0
def lin(*args):
    return [sum(c*x[i] for c,x in args if i<len(x))
             for i in range(max(len(x) for c,x in args))]
def positive(a,left=W0,right=1):
    # power series in t=(w-left)/(right-left), then clear Bernstein factors
    n=len(a)-1
    b=[sum(comb(j,i)*a[j]*left**(j-i) for j in range(i,n+1))*(right-left)**i for i in range(n+1)]
    c=[sum(comb(n-i,j-i)*b[i] for i in range(j+1)) for j in range(n+1)]
    assert min(c)>0,(left,right,c)
def posat(a,x):
    assert sum(c*x**i for i,c in enumerate(a))>0
def O(j,x):
    a=sum(comb(j-g,g)*x**g for g in range(j//2+1))
    return Q(j+1,j+2)*(1-(j+1)*x**j/a**2)
def endpoints(k):
    x,y=curve(k)
    u=lin((1,[U[k]]),(H,x))
    m=lin((1,[L]),(J,y))
    return u,m
def check():
    v=Q(1,P)
    assert (Q(5400)*v+Q('70.125'))<Q('72.19')
    assert Q('70.136221')+5477*v+301000*v*v<Q('72.2683')
    assert Q('70.136221')+5477*v+301000*v*v<Q('70.25')+5400*v
    l={}
    for k,left in zip([114,116,118],[2424,2466,2508]):
        # Grid exclusion lies inside the analytic length chart. The entire
        # two-point envelope is inside the exclusion in the length coordinate.
        S=2**23;a=Q(left*S//100,S);b=Q((left+10)*S//100,S)
        assert U[k]-H<a<b+(k-2-b)*v<U[k]+H
        u,m=endpoints(k)
        positive(lin((1,u),(-1,[a,(k-2-a+1)*v])))
        positive(lin((-1,u),(1,[b,(k-2-b-1)*v])))
        # lower and upper ends of the weight isolator are inside the tilted strip
        positive(lin((1,m),(-1,[Q("70.125"),5400*v,-LOW*v*v])))
        positive(lin((-1,m),(1,[Q("70.25"),5400*v,-HIGH*v*v])))
        assert O(k-1,Q("70.125"))<O(k+1,73)<Q(k+1,k+2)
        # derivative d/dp of p^2 * m(P/p) is greater than 130p
        positive(lin((1,[(2-i)*a for i,a in enumerate(m)]),(-130,[1])))
        l[k]=m
        print("PASS",k,"coordinates, reference, growth")
    positive(lin((-1,l[116]),(1,[Q("70.136221"),5477*v,(301000-HIGH)*v*v])))
    def diff(i,j,c=HIGH-LOW):
        return lin((1,l[i]),(-1,l[j]),(-c,[0,0,v*v]))
    positive(diff(114,116,15),Q(P,LAST-1),1)
    posat(diff(116,114,10),W0)
    positive(diff(118,116,20),W0,Q(P,P+1))
    posat(diff(116,118,6),1)
    # The error margin 7/8 is smaller than each displayed separation.
    assert HIGH-LOW<Q(1)
    print("PASS p>=2623 to 381289, signed branch separates before and after p=2623 and 381288")
    from edge_early import DATA
    for p,k,n,z in DATA:
        u,m=endpoints(k)
        assert abs(p*sum(t*Q(P,p)**i for i,t in enumerate(u))-(n-1))<1
        assert abs(p*p*sum(t*Q(P,p)**i for i,t in enumerate(m))-z)<2
    print("PASS predicted integer neighborhood at p=2623,2624")
if __name__=="__main__":check()
