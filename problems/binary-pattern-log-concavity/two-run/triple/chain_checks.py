"""Cross-check the two coefficient charts and both sides of the lower edge."""

from fractions import Fraction as F
from math import factorial

from chain_edges import read, table
from chain_low import logs
from chains import counts, eventual
from check_counts import test_differentiation
from edges import require


def both_charts(q):
    nmax = 68
    forward = table(q, nmax, q*nmax+1, False)
    backward = table(q, nmax, q*nmax+1, True)
    for m in range(nmax+1):
        require(forward[m][:q*m+1] == backward[m][:q*m+1][::-1], q, m)
    actual = counts(q, nmax)
    for j in range(4):
        lo, hi = (read(rows, q, j, rev)
                  for rows, rev in ((forward, False), (backward, True)))
        for n in range(1, nmax+1):
            for k in range(n+1):
                m = n-k-int(j != 2)
                require(lo(m, k) == hi(m, k) == actual[j][n][k], n, k, j, q)


def independent_logs(q):
    # In the two-pole decomposition, the second pole's exponent starts at
    # order q-1. For s>(q-1)*r/(q-2), the top r+1 powers of n come from
    # the first pole. Here use just the top two powers to check [t]log A
    # and [t^2]f, and use the full row recurrence to compare small columns.
    a, *b = logs(q)
    require(a[:min(q-2, 10)] == [(-1)**i for i in range(min(q-2, 10))])
    for j in range(4):
        k = 5
        s = k+int(j == 3)
        p = eventual(j, k, q)
        top = sum(p.coeff(s).values())
        next_term = sum(p.coeff(s-1).values())
        require(factorial(s)*top == (2 if j in (0, 1) else 1), q, j)
        require(next_term == s*top*(b[j][0]+F((s-1)*a[1], 2)), q, j)


if __name__ == "__main__":
    for q in range(4, 9):
        both_charts(q)
        independent_logs(q)
        test_differentiation(q)
    print("Ascending and reciprocal coefficients, endpoint shifts and log derivatives agree.")
