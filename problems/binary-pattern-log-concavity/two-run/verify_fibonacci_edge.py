"""Certify increasing scaled gaps near the high-score edge for the Fibonacci row."""

from math import comb

from verify_fibonacci_rows import explicit, triangle


def edge(n, k):
    """Coefficient of degree d in (1+w)^(n+1)/(1+w-w^2)^(k+1)."""
    d = 2*n-3*k-2
    if d < 0:
        return 0
    a, b, c = 0, 0, 1
    for j in range(d):
        a, b, c = b, c, ((n-k-2*j)*c+(n+k+2)*b+(2*k-1-n+j)*a)//(j+1)
    return c


def mixed(n, k):
    d = 2*n-3*k-2
    return sum(comb(k+i, i)*comb(n-k-i, d-2*i)
               for i in range(d//2+1) if n-k-i >= d-2*i)


def difference(k, distance):
    n = (3*k+distance)//2
    a, b, c, d = (edge(n, k+h) for h in (-1, 0, 1, 2))
    return b*b*c*c+(k+1)*a*c**3-(k+2)*b**3*d


def verify():
    check = 0
    for n in range(8, 161):
        for k in range(1, (2*n-2)//3+2):
            assert edge(n, k) == mixed(n, k) == explicit(n, k)
            check += 1
    print(f"{check:,} independent comparisons of the three counts.")
    total = 0
    for distance in range(5, 200):
        k = 200+distance % 2
        degree = 4*(distance-2)-5
        for i in (0, 2, 2*degree):
            n = (3*(k+i)+distance)//2
            for j in range(k+i-1, k+i+3):
                assert edge(n, j) == mixed(n, j)
        triangle([difference(k+2*i, distance) for i in range(degree+1)])
        total += degree+1
    print(f"5 <= 2n-3k < 200: {total:,} positive initial differences.")


if __name__ == "__main__":
    verify()
