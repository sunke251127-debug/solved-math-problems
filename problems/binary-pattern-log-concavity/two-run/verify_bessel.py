"""Check tilted Bessel coefficients directly using rational arithmetic."""

from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def finite_completion(a, k):
    u = [1 / ((i+1)*(a+i)) for i in range(k+2)]
    d = u[-2] - u[-1]
    while u[-1] > d:
        u.append(u[-1]-d)
    v = [0] + [1/t for t in u]
    u.append(0)
    assert all(x+z >= 2*y for q in (u, v) for x, y, z in zip(q, q[1:], q[2:]))
    return len(u)-1


def exact(f, g):
    return [sum(f[i]*g[j-i] for i in range(j+1)) for j in range(len(f))]


def coefficients(a, n):
    return [1 / (factorial(i)*prod((a+j for j in range(i)), start=Q(1)))
            for i in range(n)]


def check_tilts():
    n = 18
    parameters = sorted({Q(j, 4) for j in range(1, 17)} |
                        {Q(1499, 1000), Q(1501, 1000), Q(11, 3), Q(23)})
    cases = failures = 0
    lengths = []
    for a in parameters:
        f = coefficients(a, n)
        H = exact(f, f)
        beta = [1 / (4*(2*a+1))] + [
            (j+2)*(2*a+j)/(4*(2*a+2*j+1)*(2*a+2*j+3)) for j in range(n-3)]
        witness = 6 / (2*a+3)
        for k in range(n-2):
            lengths.append(finite_completion(a, k))
        for t in sorted({Q(1), Q(1, 2), Q(2), Q(5, 7), Q(123, 101), witness}):
            p = exact([x*t**i for i, x in enumerate(f)], f)
            v = [x/y for x, y in zip(p, H)]
            assert v[:2] == [1, (1+t)/2]
            for k, b in enumerate(beta):
                assert v[k+2] == (1+t)*v[k+1]/2-b*(1-t)**2*v[k]
                D = v[k+1]**2-v[k]*v[k+2]
                if a >= Q(3, 2):
                    assert (D == 0 if t == 1 else D > 0)
                if a == Q(3, 2):
                    assert D == ((1-t)**2 / 16)**(k+1)
                if k == 1 and t == witness and a < Q(3, 2):
                    assert D < 0
                    failures += 1
                cases += 1
    print(f"{cases:,} exact determinants, {failures} failing witnesses, "
          f"{len(lengths):,} prefix completions through degree {max(lengths)}.")


def law(x, d):
    return [(x*(1-d))**i/(factorial(i) *
            prod((1-d+j*d for j in range(i)), start=Q(1))) for i in range(4)]


def mixed():
    scales = [Q(i, 2) for i in range(1, 8)]
    shapes = [Q(i, 10) for i in range(10)]
    pairs = compatible = 0
    for x, y, d, e in product(scales, scales, shapes, shapes):
        f, g = law(x, d), law(y, e)
        H = exact(f, g)
        M = exact([i*v for i, v in enumerate(f)], g)
        D = [(x+y)*l-k*x*h for k, (l, h) in enumerate(zip(M, H))]
        assert D[2] == x*y*(y*e-x*d)
        assert D[3]-(x+y)*D[2] == 2*x*y*((x*d)**2/(1+d)-(y*e)**2/(1+e))
        assert (not any(D)) == (d == e and (d == 0 or x == y))
        pairs += 1
        compatible += not any(D) and d <= Q(2, 5)
    print(f"{pairs:,} independent pairs, {compatible} satisfy the classification.")


if __name__ == "__main__":
    check_tilts()
    mixed()
