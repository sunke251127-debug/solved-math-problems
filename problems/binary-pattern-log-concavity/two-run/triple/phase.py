"""Integer certificates for the weighted phase theorem in ../triple-phase.md.

The three formal variables are (u,z,w) in the interior, (n,z,w) at low scores.
The estimate of the boundary at z=1 uses only outward rounded rational arithmetic.
"""
from fractions import Fraction as Q
from math import comb, factorial as fac, prod

from edges import require
from rigorous import S, Interval, ONE
from refined import get_jets


class Poly(dict):
    """Sparse polynomial with rational coefficients."""

    def __init__(self, source):
        if isinstance(source, (int, Q)):
            source = {(0, 0, 0): source}
        super().__init__((p, a) for p, a in source.items() if a)

    def __add__(self, other):
        c = dict(self)
        for p, a in Poly(other).items():
            c[p] = c.get(p, 0)+a
        return Poly(c)

    __radd__ = __add__

    def __neg__(self):
        return Poly({p: -a for p, a in self.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        c = {}
        other = Poly(other)
        for (i, j, k), a in self.items():
            for (r, s, t), b in other.items():
                p = (i+r, j+s, k+t)
                c[p] = c.get(p, 0)+a*b
        return Poly(c)

    __rmul__ = __mul__

    def __pow__(self, d):
        require(d >= 0)
        return self*self**(d-1) if d else Poly(1)

    def euler(self):
        return Poly({p: a*p[0] for p, a in self.items()})

    def coeff(self, i, k=0):
        return Poly({(0, j, 0): a for (r, j, t), a in self.items() if r == i and k == t})


u, z, w = (Poly({p: 1}) for p in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))


def reduced(q):
    """Reduce 8 z^3 w^3 S modulo w^2 = A, for a chain with cap q."""
    require(q >= 3)
    P = Poly({(j, 0, 0): 1 for j in range(q)})
    Q0 = Poly({(q-2, 1, 0): 1})
    A = P**2+4*Q0
    DP = P.euler()
    B = P*DP+2*(q-2)*Q0  # D(A)/2
    X = 2*z+u*(P+w)
    Y = u*((P+DP+w)*w+B)
    Z = u*((P+2*DP+DP.euler()+w)*w**3+(2*B+B.euler())*w**2-B**2)
    raw = Y*(w*X+Y)**2+Y**2*X*w-Z*X**2
    result = Poly(0)
    for r in range(1+max(k for i, j, k in raw)):
        part = Poly({(i, j, k % 2): a for (i, j, k), a in raw.items() if k == r})
        result += part*A**(r//2)
    return result


def sign_certificate():
    f = reduced(3)
    require(f.coeff(2, 0) == 4*(3*z-2*z**2-4*z**3))
    require(f.coeff(2, 1) == 4*(3*z-2*z**2))
    require(f.coeff(3, 0) == 4*(4+17*z+14*z**2-12*z**3-12*z**4))
    require(f.coeff(3, 1) == 4*(4+14*z+10*z**2-8*z**3))
    require(all(i >= 2 and k in (0, 1) and (i < 4 or a > 0)
                for (i, j, k), a in f.items()))
    print(f"Reduced phase polynomial: {len(f)} nonzero terms, all signs certified.")


def leading_counts(j, k):
    """Eventual polynomial for the weighted count via the three block types."""
    n = u
    out = Poly(0)
    # Each prefix is (score offset, power of L, power of 1+L).
    prefixes = (((0, 1, 0), (-1, 0, 0)), ((0, 1, 0), (1, 2, 0)),
                ((0, 0, 1),), ((0, 1, 1),))
    for offset, r, t in prefixes[j]:
        target = k-offset
        for c in range(target//3+1):
            for b in range((target-3*c)//2+1):
                a = target-3*c-2*b
                m = a+b+c
                degree = m+r+c+t-1
                require(degree >= 0)
                # [x^n] x^target L^(m+r) (1+L)^(c+t).
                v = n-target-m-r
                f = prod(v+i for i in range(1, degree+1))
                out += f*z**(b+2*c)*Q(comb(m, c)*comb(m-c, b), fac(degree))
    return out


def at_root(p, root):
    """Reduce p(z) modulo root(z) whose sole positive root lies in (0,1]."""
    d = max(b for a, b, c in root)
    while p:
        i = max(b for a, b, c in p)
        if i < d:
            break
        p -= root*z**(i-d)*Q(p[0, i, 0], root[0, d, 0])
    return p.get((0, 0, 0), 0), p.get((0, 1, 0), 0)


def positive_at_root(c, d, root):
    """Sign of c+d*z at the unique positive zero of a decreasing root polynomial."""
    if not d or c*d >= 0:
        return c+d > 0
    value = sum(a*(-Q(c, d))**j for (i, j, k), a in root.items())
    return d*value > 0


def low_certificate():
    common = 3-2*z-2*z**2
    table = [
        {1: (1-z)*(z+3), 2: (6-4*z-5*z**2)*Q(1, 2)},
        {2: (6-5*z-3*z**2)*Q(1, 2), 3: 3-2*z-3*z**2},
        {1: 3-2*z, 2: 3-2*z-3*z**2},
        {2: 3*(1-z), 3: 3-2*z-4*z**2},
    ]
    beta = [(Q(1457, 16), -Q(7, 2)), (Q(1349, 16), -Q(5, 2)),
            (Q(351, 4), -3), (81, -2)]
    for j in range(4):
        e = int(j == 3)
        b = [leading_counts(j, k) for k in range(8-e)]
        C = 2 if j <= 1 else 1
        for k in range(1, 7-e):
            s = k+e
            D = (s*b[k]**2-(s+1)*b[k-1]*b[k+1])*Q(fac(s)**2, s*C*C)
            if (j, k) == (1, 1):
                require(D.coeff(2*s) == Poly(Q(1, 2)))
                continue
            root = table[j].get(s, common)
            require(not D.coeff(2*s) and D.coeff(2*s-1) == root, j, k)
            if (j, k) == (2, 1):
                continue
            c, d = at_root(D.coeff(2*s-2), root)
            require(positive_at_root(c, d, root), j, k, c, d)
            if s == 6:
                require((c, d) == beta[j], j, c, d)
    print("All small-column coefficients, including signs at the critical weights, certified.")

def jets(y):
    f, amps = get_jets(y, 5)
    h, v, dv, ddv = (y*f[i]*fac(i) for i in range(1, 5))
    s = 1+h
    a, da = h/s, v/s**2
    dda = dv/s**2-2*v**2/s**3
    V, g = v/s**3, h*s**2/v
    dg = g*(v/h+2*v/s-dv/v)/da
    beta = []
    for j, A in enumerate(amps):
        # M = log(A_j)-[j!=2] log(lambda)+(log(1+h)-log(v))/2.
        # The extra constant factor y in get_jets for IV cancels in the ratios.
        dM = A[1]/A[0]-int(j != 2)*h+(v/s-dv/v)/2
        ddM = 2*A[2]/A[0]-(A[1]/A[0])**2-int(j != 2)*v
        ddM += (dv/s-(v/s)**2-ddv/v+(dv/v)**2)/2
        second = (ddM-dM*dda/da)/da**2
        B = (1+int(j == 3))/V-a*(second+1/(2*V**2))
        beta.append(-B/dg)
    return g, a, beta


def boundary():
    den = 10**17
    i = 3751546096985908
    low, high = (ONE*i/den).lower(), (ONE*(i+1)/den).upper()
    require(jets(low)[0].b < S < jets(high)[0].a)
    _, a, beta = jets(Interval(low.a, high.b))
    require(3971259038200690*S < a.a*den and a.b*den < 3971259038200692*S, a)
    for B, q in zip(beta, (762742, 1127050, 981685, 345994), strict=True):
        require(q*S < B.a*10**6 and B.b*10**6 < (q+1)*S, B, q)
    print("Boundary at unit weight: 0.03971259038200690 < alpha < 0.03971259038200692.")
    print("All four order-one displacements checked to six decimals.")


def weighted_sample():
    # Hit weights get a common denominator 2^(2n) while appending the bits.
    # Rebuild the small-column polynomials from a suffix counter at z=1/2.
    from collections import Counter
    from check_counts import spellings
    for j in range(4):
        poly = [leading_counts(j, k) for k in range(8-int(j == 3))]
        for base, short, long in spellings(j):
            v = Counter({("", 0): 1})
            for n in range(1, 44):
                new = Counter()
                for (state, score), c in v.items():
                    for bit in "01":
                        word = state+bit
                        hits = int(word.endswith(short))+int(word.endswith(long))
                        k = score+hits+int(word.endswith(base))
                        if k < len(poly):
                            new[word[-3:], k] += c << (2-hits)
                v = new
                if n < 24:
                    continue
                for k, f in enumerate(poly):
                    p = sum(a*n**i*Q(1, 2**r) for (i, r, _), a in f.items())
                    cnt = sum(c for (s, t), c in v.items() if t == k and s.endswith("1"))
                    require(p*(1 << (2*n)) == cnt, n, k, base, short, long)

    # Independent exact row test, with no use of the asymptotic error term.
    from edges import polynomials, access
    table = polynomials(1024)
    for n in (512, 768, 1000, 1024):
        for j in range(4):
            C = access(table, j)
            b = [C(n-k-int(j != 2), k) for k in range(1+(3*n-(3, 2, 0, 3)[j])//4)]
            fails = []
            for k in range(1, len(b)-1):
                s = k+int(j == 3)
                v = s*b[k]**2-(s+1)*b[k-1]*b[k+1]
                if v <= 0:
                    fails.append(k)
                require(v != 0 and b[k]**2 > b[k-1]*b[k+1], n, j, k)
            require(fails == list(range(2, fails[-1]+1)), n, j, fails)
            require(abs(fails[-1]*10**6-39713*n) <= 2*10**6, n, j, fails[-1])
    print("16 weighted suffix tests and 16 complete high-length rows agree.")


if __name__ == "__main__":
    sign_certificate()
    low_certificate()
    boundary()
    weighted_sample()
