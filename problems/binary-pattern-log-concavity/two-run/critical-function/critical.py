"""Certify the odd-column first-correction threshold by integer arithmetic.
Usage: python -B -E -S critical.py 1 2 3 10 100
Only a candidate column is proposed by an approximation. Both its weight
bracket and its optimality among *all* odd columns are proved by exact signs.
This is not a solver for the short-string cutoff.
"""
from fractions import Fraction as F
from sys import argv

def sign(p,m,z):
    """Sign of d_{m-1}; z is the original activity as a nonnegative Fraction."""
    assert p>=1 and m>=2 and m%2==0 and z>=0
    A=p*z.denominator
    B=z.numerator*z.denominator
    x,y,u,v=1,A,0,0
    for _ in range(m-2):
        x,y,u,v=y,A*y+B*x,v,A*v+B*(x+u)
    w=A*y+B*x
    h=A*v+B*(x+u)
    d=(p+2)*x*y*w+2*m*v*x*w-(m-1)*u*y*w-(m+1)*h*x*y
    return (d>0)-(d<0)

def bracket(p,m,digits):
    assert m>p+1 and m%2==0
    D=10**digits
    lo,hi=0,p**4*D
    while sign(p,m,F(hi,D))>0:hi*=2
    while hi-lo>1:
        k=(lo+hi)//2
        if sign(p,m,F(k,D))>0:lo=k
        else:hi=k
    return F(lo,D),F(hi,D)

def certificate(p,m,digits=14):
    lo,hi=bracket(p,m,digits)
    if sign(p,m-2,hi)>0 and sign(p,m+2,hi)>0:
        assert sign(p,m,lo)>0>=sign(p,m,hi)
        return lo,hi
    return None

def critical(p,digits=14):
    assert p>0
    # Search near the asymptotic center. There is no assumption in the proof
    # that the window suffices: a missing certificate raises an exception.
    mid=2*round(F(173358351657812187,10**17)*(p+1)/2)
    for m in [mid,mid-2,mid+2,mid-4,mid+4]:
        if m<=p+1: continue
        answer=certificate(p,m,digits)
        if answer:return m-1,answer
    raise ValueError('No unique minimizer certified in this window. Increase precision or use algebraic root comparison.')

def decimal(x,digits):
    val=x*10**digits
    assert val.denominator==1
    u,v=divmod(val.numerator,10**digits)
    return str(u)+'.'+str(v).zfill(digits)

def main():
    digits=14
    print('P | unique j | lower (strict) | upper')
    for p in (map(int,argv[1:]) if len(argv)>1 else [*range(1,21),25,50,100,200,500]):
        j,(a,b)=critical(p,digits)
        print(p,j,decimal(a,digits),decimal(b,digits),sep=' | ',flush=True)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
