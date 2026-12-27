"""Exact algebraic check of the lowest coefficient expressions."""
from fractions import Fraction
from itertools import combinations_with_replacement
from bottom_counts import bottom, representative

# q^2=79q-1, t=(1+q)/9
class Quad(tuple):
    def __new__(cls,a,b=0):
        if isinstance(a,cls):
            return a
        return tuple.__new__(cls,(Fraction(a),Fraction(b)))
    def __add__(self,r):
        a,b=Quad(r)
        return Quad(a+self[0],b+self[1])
    __radd__=__add__
    def __sub__(self,r):
        return self+(-Quad(r))
    def __rsub__(self,r):
        return Quad(r)-self
    def __neg__(self):
        return Quad(-self[0],-self[1])
    def __mul__(self,r):
        a,b=Quad(r)
        c,d=self
        return Quad(a*c-b*d,b*c+a*d+79*b*d)
    __rmul__=__mul__
    def __pow__(self,r):
        if not r:return Quad(1)
        a=self**(r//2)
        return a*a*(self if r&1 else 1)

q=Quad(0,1)
t=(1+q)*Fraction(1,9)
assert t*t==q and q*q==79*q-1

def origin(n,pos):
    """Integer increment above the all-zero word, after the common rescaling."""
    x=[1,8]
    f=[0,1]
    for _ in range(n):
        x.append(9*x[-1]-x[-2])
        f.append(9*f[-1]-f[-2])
    i,j=pos[0],pos[-1]
    if i==j:
        return (8-2**(3-len(pos)))*x[i]*x[n-i]
    if len(pos)==2 or pos[1] in (i,j):
        a=6 if pos.count(i)==2 else 4
        b=6 if pos.count(j)==2 else 4
        return a*x[i]*x[n-i]+b*x[j]*x[n-j]+len(pos)*x[i]*f[j-i]*x[n-j]
    u=pos[1]
    return (4*(x[i]*x[n-i]+x[u]*x[n-u]+x[j]*x[n-j])
        +2*(x[i]*f[u-i]*x[n-u]+x[i]*f[j-i]*x[n-j]+x[u]*f[j-u]*x[n-j])
        +x[i]*f[u-i]*f[j-u]*x[n-j])

def value(n,pos):
    c0=77*(1+q)*(1+q**(n+1))
    c1=9*(1-q)*(1-q**(n+1))
    c2=(1+q)*(1+q**(n+1))
    i,j=pos[0],pos[-1]
    X,Y=q**i,q**(n-j)
    if i==j:
        return (8-2**(3-len(pos)))*(c0+693*q*(X+Y))
    if len(pos)==2 or pos[1] in (i,j):
        a=6 if pos.count(i)==2 else 4
        b=6 if pos.count(j)==2 else 4
        l=len(pos)
        Z=q**(j-i)
        return ((a+b)*c0+l*c1+693*q*(a*X+b*Y+(a*Y+b*X)*Z)
            +l*(1-q*q)*(1-Z)*(X+Y)-l*9*(1-q)*(Z-q*X*Y))
    U,V=q**(pos[1]-i),q**(j-pos[1])
    A=2781*q+4*(1-q*q)
    E=2781*q-4*(1-q*q)
    R=19-17*q
    S=17-19*q
    return (12*c0+6*c1+c2+(A+E*U*V)*(X+Y)
            +(-R+S*q*X*Y)*(U+V)-S*U*V+R*q*X*Y
            +2772*q*(X*U+Y*V)-9*q*(X+Y)*(U+V))

def verify(stop=10):
    checks = 0
    for n in range(stop+1):
        base = bottom((0,)*(n+1))
        for r in [1,2,3]:
            for w in combinations_with_replacement(range(n+1),r):
                u = origin(n, w)
                assert value(n,w)==u*7623*t**(n+2), (n,w)
                assert 16*(bottom(representative(n,w))-2**r*base)==4**(n+1)*2**r*u
                checks += 1
    print("Exact checks in the quadratic field:",checks)


if __name__ == "__main__":
    verify()
