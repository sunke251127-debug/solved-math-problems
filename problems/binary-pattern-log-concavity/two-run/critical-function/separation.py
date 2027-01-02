"""Check the low-degree substitutions, Mahler size and explicit log comparisons."""
from itertools import product
from math import factorial
from fractions import Fraction as Q
from finite import horner
from eliminate import A

def F(m,L,r,t):
    return (r*((L-1)*r+L+1)-r*((L+1)*r+L-1)*t**3
            +t*(1-t)*(L*(r**3+1)+2*m*(r-1)**2*(r+1))
            +t*(1+t)*(m*m*(r-1)*(r+1)**2+r*(r-1)))

def exp(x):
    x=Q(x)
    sn=sum(x**k/factorial(k) for k in range(121))
    assert 0<=x<=33
    return sn,sn+2*x**121/factorial(121)

def main():
    # Cleared identity has degrees <=2,1,5,3 in m,L,r,t.
    for m,L,r,t in product(range(4,7),[2,3],range(2,8),range(2,6)):
        X=Q(1-r,1+r)
        y=X*Q(1+t,1-t)
        assert (1+r)**5*(1-t)**3*horner(A(m,L,X*X),y)==-4*(r-1)**2*F(m,L,r,t)
    # Discriminant in x before the rational change of coordinates.
    for m,L,y in product(range(4,9),range(2,5),range(2,7)):
        a=y+L+2*m
        b=-y*(m*m+1+2*m*y)
        c=y*y*(m*m*y-L)
        assert b*b-4*a*c==y*y*((m*m+1)**2+4*L*(L+2*m)-4*(m*m-1)*(m+L)*y)
    assert exp(32)[1]<10**14<exp(33)[0]
    assert exp(Q(33,10))[1]<32 and exp(Q(8,5))[0]>4 and exp(Q(16,5))[0]>16
    assert exp(2)[1]<9<exp(3)[0] and exp(Q(1,2))[1]<2 and exp(3)[0]>3
    assert Q(99,100)*Q(33,10)**3/(4*Q(21,10)*Q(21,20)**3)>Q(18,5)
    assert Q(18,5)*10**7>28*33**4
    print("PASS rational substitution, discriminant, explicit degree constants")
if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    main()
