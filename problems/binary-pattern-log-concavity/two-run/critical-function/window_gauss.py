"""Generate and certify the paired Gauss-Legendre rules. Python stdlib.
Usage: python -B -S window_gauss.py [--write-header]
"""
from math import cos, pi
from fractions import Fraction as F
from argparse import ArgumentParser
from pathlib import Path
def point(n,x,D):
    a,b=D,x
    for j in range(2,n+1):
        a,b=b,((2*j-1)*x*b//D-(j-1)*a)//j
    return a,b
def pair(n,i):
    # cos supplies seeds only. The full proof is by rational interval recurrence.
    D=1<<160
    x=int(D*cos(pi*(i-.25)/(n+.5)))
    for _ in range(5):
        f,g=point(n,x,D)
        x-=g*(D*D-x*x)//(n*(D*f-x*g))
    # For endpoint signs evaluate with much higher precision. For the
    # (n-1)-st polynomial at the root use the elementary |P_m'| <= m^2.
    e=1<<(2*n)
    a=x-(1<<38);b=x+(1<<38)
    def sign(x):
        u,v,s,t=e,e,x*(e//D),x*(e//D)
        for j in range(2,n+1):
            u,v,s,t=s,t,((2*j-1)*x*s//D-(j-1)*v)//j,-(((j-1)*u-(2*j-1)*x*t//D-1)//j)
        return u,v,s,t
    l,r,p,q=sign(a)
    h,j,g,m=sign(b)
    assert (p>0>m or q<0<g) and 0<a<b<D
    R=n*n*(b-a)*(e//D)
    l-=R;r+=R
    assert l*r>0
    lower=F(2*(D*D-b*b)*e*e,D*D*n*n*max(l*l,r*r))
    upper=F(2*(D*D-a*a)*e*e,D*D*n*n*min(l*l,r*r))
    return (F(a,D),F(b,D)),(lower,upper)
def qwire(lo,hi):
    q=float(lo)
    # Encoded binary64 with 4 units of 2^-52 relative margin; both endpoints exact.
    from math import nextafter,inf
    a,b=q,q
    for _ in range(4):
        a=nextafter(a,0)
        b=nextafter(b,inf)
    assert 0<a and F(a)<=lo<=hi<=F(b)
    return 'I('+a.hex()+','+b.hex()+')'
def rule(n):
    vals=[pair(n,i) for i in range(n//2,0,-1)]
    assert all(a[0][1]<b[0][0] for a,b in zip(vals,vals[1:]))
    assert sum(w[0] for x,w in vals)<=1<=sum(w[1] for x,w in vals)
    print('Certified',n,'nodes and weights',flush=True)
    return 'const Node Q'+str(n)+'[]={\n'+',\n'.join(' {'+qwire(*x)+','+qwire(*w)+'}' for x,w in vals)+'\n};\n'
def main(write_header=False):
    z='// Produced and checked by window_gauss.py. Each line represents two nodes.\n'
    z+=rule(512)+rule(848)
    header = Path(__file__).resolve().with_name('window_gauss.hpp')
    if write_header:
        header.write_bytes(z.encode('ascii'))
    else:
        assert z.encode('ascii') == header.read_bytes()
    print('PASS quadrature tables')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write-header', action='store_true',
                        help='Regenerate window_gauss.hpp in this source directory')
    main(parser.parse_args().write_header)
