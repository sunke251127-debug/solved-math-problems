"""Exact checks for the conservative quantitative bounds and the right-ray witnesses."""
from fractions import Fraction as Q
from math import comb
from axis_cutoff import C,ray
from last_value import solve
def b3(k,n,z):
    return sum(comb(k-i,i)*comb(n-k+i,k+1)*z**i for i in range(k//2+1) if n-k+i>=k+1)
def test_ray():
    count=0
    for P in [1,2,3,4,6,17,35,381289,10**19]:
        for K in list(range(1,82))+[115,117,138,239,403]:
            r=ray(P,K)
            j=r.j;z=r.start
            if P==1:
                if j==1:
                    rate=Q(4,3)-Q(2,3*z)
                else:
                    n=solve(1,K).n
                    b,m,d=[b3(j+i,n,z) for i in [-1,0,1]]
                    rate=Q((j+1)*(b*d-m*m),z*m*m)
                assert rate>solve(1,j+2).rate>Q(2,3)
                assert r.allows(1,j) and not r.allows(1,j+1)
            else:
                f,g=1,P
                for i in range(j-1):f,g=g,P*g+z*f
                rate=Q((j+1)*((j+1)*z**j-g*g),(j+2)*z*g*g)
                assert rate>Q(2,(j+2)*P*P)
                assert r.factor==P*P*(j+2)
            assert r.allows(P,K)
            p=r.max_p()
            assert r.allows(p,K) and not r.allows(p+1,K)
            assert r.allows(p,r.max_k(p)) and not r.allows(p,r.max_k(p)+1)
            count+=1
    print("PASS right-ray bounds and witnesses",count)
def test_scale():
    w=Q(1,2**32768);L=2**64;k=L**256;J=2**530
    assert w*k*k==1
    assert 65536*(1+w)<C*w
    assert 64<C
    assert 1200*2*90**2<2**26<C
    assert (k+2)*Q(J,k)**5<Q(1,2**1001) and 50*w*J**3<Q(1,2**1002)
    assert (1-Q(1,2**530))*(1+Q(1,2**1000))**2<(1-Q(1,2**1000))**2
    # Inner arc inequalities, large radii. Check bounds for L at its left endpoint.
    assert 2*Q(1,L**79)<Q(1,32) and 16*Q(1,L**112)<Q(1,32)
    assert Q(L**5,L**114)+2*Q(L**6,L**228)<Q(1,128)
    assert L**7//32>16+500*64
    assert L//2>16+540*64
    # Small radii. N=2^512 is the worst boundary in these tests.
    N=2**512
    assert 4*96**4*k**2*2**94*2**32<=L**(8*93)
    assert L**12>6*95*N and 95**2*2**16<2**32
    assert Q(2**36,2**160)<Q(1,32) and Q(2**20,2**224)<Q(1,32)
    assert Q(2**14,2**224)+Q(2**50,2**448)<Q(1,128)
    assert 2**64//8>30+2*512 and 2**170//2**96>30+2*512
    print("PASS numerical margins in the analytic inequalities")
if __name__=='__main__':
    if not __debug__:raise SystemExit("requires assertions")
    test_scale()
    test_ray()
