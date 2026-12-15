"""Exact numerators in Q[y, W] where W^2=(1+y+y^2)^2+4y."""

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


P = {0: 1, 1: 6, 2: 3, 3: 2, 4: 1}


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
Q = 1+Y+Y*Y
W = Pair({}, {0: 1})
L = 2+Y*(Q+W)
DP = Pair(D(P))


def advance(f, j, k, e):
    # D(f/(W^j L^k y^e)) = advance(f,...)/(2 W^(j+2) L^(k+1) y^e)
    return L*(f.derivative()-(j*DP+2*e*Pair(P))*f)-k*L.derivative()*f


def generate():
    # D log lambda = N1/(2 W L)
    N = [None, Y*(2*W*(Q+W)+2*W*(Y+2*Y*Y)+DP)]
    for j in range(1, 4):
        N.append(advance(N[j], 2*j-1, j, 0))
    amp = []
    for f, b, e in [((Q+W)*(L+2+2*Y)+2*Y*L, 1, 0),
                    (Q+W+L, 0, 0), (Q+W, 0, 0), (L, 0, 1)]:
        F = [f]
        for j in range(2):
            F.append(advance(F[-1], 2*j+1, b+j, e))
        amp.append((F, b, e))
    return N, amp


NUMS, AMPS = generate()
