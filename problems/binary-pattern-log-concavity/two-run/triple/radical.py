"""Exact numerators in Q[y, W] where W^2=(1+...+y^(q-1))^2+4y^(q-2)."""

from collections import Counter


def times(f, g):
    p = Counter()
    for j, a in f.items():
        for k, b in g.items():
            p[j+k] += a*b
    return p


def plus(*fs):
    p = Counter()
    for f in fs:
        p.update(f)
    return {k: v for k, v in p.items() if v}


def scale(f, s):
    return {k: v*s for k, v in f.items() if v*s}


def D(f):
    return {k: k*v for k, v in f.items() if k}


def system(q):
    """The two roots and their derivative data for one cap."""
    if q < 3:
        raise ValueError("cap must be at least 3")
    Q0 = {j: 1 for j in range(q)}
    P = plus(times(Q0, Q0), {q-2: 4})

    class Pair:
        def __init__(self, a, b=None):
            self.a, self.b = a, {} if b is None else b

        def __add__(self, other):
            if type(other) is int:
                other = Pair({0: other})
            return Pair(plus(self.a, other.a), plus(self.b, other.b))

        __radd__ = __add__

        def __sub__(self, other):
            return self+(-1)*other

        def __mul__(self, other):
            if type(other) is int:
                return Pair(scale(self.a, other), scale(self.b, other))
            return Pair(plus(times(self.a, other.a), times(P, times(self.b, other.b))),
                        plus(times(self.a, other.b), times(self.b, other.a)))

        __rmul__ = __mul__

        def derivative(self):
            # 2P times the Euler derivative.
            return Pair(scale(times(P, D(self.a)), 2),
                        plus(scale(times(P, D(self.b)), 2), times(D(P), self.b)))

    Y = Pair({1: 1})
    Q = Pair(Q0)
    W = Pair({}, {0: 1})
    L = 2+Y*(Q+W)
    DP = Pair(D(P))

    def advance(f, j, k, e):
        # D(f/(W^j L^k y^e)) = advance(f,...)/(2 W^(j+2) L^(k+1) y^e)
        return L*(f.derivative()-(j*DP+2*e*Pair(P))*f)-k*L.derivative()*f

    # D log lambda = N1/(2 W L)
    N = [None, Y*(2*W*(Q+W)+2*W*Pair(D(Q0))+DP)]
    for j in range(1, 4):
        N.append(advance(N[j], 2*j-1, j, 0))
    amp = []
    first = (Q+W)*(L+2*Pair({i: 1 for i in range(q-1)}))+2*Pair({q-2: 1})*L
    for f, b, e in [(first, 1, 0),
                    (Q+W+L, 0, 0), (Q+W, 0, 0), (L, 0, 1)]:
        F = [f]
        for j in range(2):
            F.append(advance(F[-1], 2*j+1, b+j, e))
        amp.append((F, b, e))
    return P, W, L, N, amp, Pair


P, W, L, NUMS, AMPS, Pair = system(3)
