"""Exact cross-checks for rectangular ranges of weights and lengths."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb


@cache
def mass(p, z, edge, r):
    def tile(j):
        return sum(comb(j-i, i)*p**(j-2*i)*z**i for i in range(j//2+1))
    return tile(r)+edge*tile(r-1)


@cache
def limit(base, start, use_degree, p, z, k):
    # Independently take the ratio of the three leading coefficients.
    e = int(base != start)
    r = k+int(base and not start)
    s = k+int(base and start)
    a, b, c = (mass(p, z, e, j) for j in (r-1, r, r+1))
    return ((s if use_degree else k)+1)*(1-F(s, s+1)*a*c/b**2)


def predicted(base, start, use_degree, P, Q, l, u, K):
    weight = u
    if base != start and P == 1 and K+int(base and not start) <= 2:
        weight = min(u, max(l, F(2, 3)))

    def best(p, z):
        return min(limit(base, start, use_degree, p, z, k) for k in (K, K+1))

    first = best(P, weight)
    if base and start and not use_degree and K % 2 == 0:
        second = best(Q, l)
        return min(first, second), (first < second)-(first > second)
    return first, None


def compare():
    checked = 0
    order = {-1: 0, 0: 0, 1: 0}
    weights = sorted({F(j, 12) for j in range(13)} | {F(7, 11), F(19, 25)})
    intervals = [(i, j) for i in range(len(weights)) for j in range(i, len(weights))]
    caps = [(1, 1), (1, 3), (1, 8), (2, 2), (2, 5), (3, 8), (5, 7)]
    for b, s, d in product(range(2), repeat=3):
        for P, Q in caps:
            grid = [(p, z) for p in range(P, Q+1) for z in weights]
            tail = {(p, z): limit(b, s, d, p, z, 19) for p, z in grid}
            for K in range(18, 0, -1):
                for p, z in grid:
                    tail[p, z] = min(tail[p, z], limit(b, s, d, p, z, K))
                per_weight = [min(tail[p, z] for p in range(P, Q+1)) for z in weights]
                for i, j in intervals:
                    actual = min(per_weight[i:j+1])
                    forecast, side = predicted(b, s, d, P, Q, weights[i], weights[j], K)
                    assert forecast == actual, (P, Q, i, j, K, forecast, actual)
                    if side is not None:
                        order[side] += 1
                    checked += 1
    assert min(order.values()) > 0
    return checked, order


if __name__ == "__main__":
    cases, outcomes = compare()
    print(f"Parameter boxes: {cases:,} minima. Two candidates: "
          f"{outcomes[1]:,} first, {outcomes[-1]:,} second and {outcomes[0]:,} ties.")
