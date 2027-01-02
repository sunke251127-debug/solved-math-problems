"""Exclude rational coordinates of the eight limiting return contacts."""
from math import isqrt
import edge_modular as reduction

PRIMES = (251, 269, 251, 269, 257, 271, 257, 257)


def check(k, prime):
    a = 23 if k <= 120 else 24
    j = k + 1 - k % 2
    assert prime > 2*k+3 and all(prime % i for i in range(2, isqrt(prime)+1))
    reduction.K, reduction.P = k, prime
    reduction.setup(a)
    assert len(reduction.A) == j//2+1
    assert len(reduction.R) == j+1 and len(reduction.S) == j
    for i, row in enumerate(reduction.rows, k):
        assert len(row) == a+1
        assert all(len(f) == 2*i-2*g and f[-1] for g, f in enumerate(row))
    assert reduction.special() == [0]*8
    assert not reduction.horizontal()
    assert not reduction.vertical()
    print("PASS", k, "piece", a, "prime", prime, "exponent", 2*k+1-2*a,
          "finite coordinates, infinity, base loci", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(PRIMES) == 8
    for score, modulus in enumerate(PRIMES, 116):
        check(score, modulus)
