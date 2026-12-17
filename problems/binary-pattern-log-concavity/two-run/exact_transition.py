"""The exact first nonpositive factorial determinant for every odd column.

Use 'python3 exact_transition.py --p 1 --k 3' for one evaluation or omit
the arguments to run the finite part of the proof in exact-transition.md.
All arithmetic, including the final rounding, is integer arithmetic.
"""

from argparse import ArgumentParser
from math import isqrt

from verify_columns import differences
from verify_transition import determinant, mass, require


def horner(p, coefficients):
    out = 0
    for c in coefficients:
        out = out*p + c
    return out


def trace_numerator(p, k):
    """Trace numerator at indices 2k+2, 2k+3, 2k+4 by fast doubling."""
    def pair(n):
        if not n:
            return 0, 1
        a, b = pair(n//2)
        c = a*(2*b-p*a)
        d = a*a + b*b
        return (d, p*d+c) if n % 2 else (c, d)

    a, b = pair(2*k+2)
    u = 2*a + (p+2)*b
    v = 2*b + (p+2)*(a+p*b)
    return (p+1)*(2*v-p*u) + p*u


def parts(p, k):
    """Return P, B, D, Q with X=(P - B sqrt(D))/Q."""
    D = p*p+4
    E = (p+1)**2*D-p*p
    A1 = horner(p, [18, 108, 282, 648, 1080, 1224, 960, 384])
    A0 = horner(p, [31, 80, 207, 338, 368, 208, -360, -272])
    B1 = horner(p, [18, 48, 198, 432, 840, 1296, 1440, 1344, 384])
    B0 = horner(p, [5, 12, 61, 122, 252, 348, 392, 400, 160])
    P = 24*D*E*trace_numerator(p, k) + p*D*(k*A1+A0)
    B = p*(24*k*k*p*D*E + k*B1-B0)
    return P, B, D, 24*p*D*D*E


def threshold(p, k):
    """First N=n-1 where G<=1. Add one for the actual word length."""
    if p < 1 or k < 1 or k % 2 == 0:
        raise ValueError("Expected p >= 1 and k positive odd.")
    if p == k == 1:
        return 24
    P, B, D, Q = parts(p, k)
    # B sqrt(D) is irrational. Replacing it by its floor before
    # the outer ceiling changes no result, even at a multiple of Q.
    return (P-isqrt(D*B**2)+Q-1)//Q


def large_p_candidate(p, k):
    """The polynomial answer in a fixed parity for odd k through 15."""
    remainder = 4*p*p + (4*k+8)*p + 4
    whole, rest = divmod(trace_numerator(p, k)-remainder, p*(p*p+4))
    require(rest == 0, "trace division", p, k)
    return whole - k*k + (5*k+3*p+1)//2 + 1


def positive_table(values):
    coeff = differences(values)
    require(coeff[0] > 0 and min(coeff) >= 0, "Newton certificate", coeff)
    return len(coeff)


def check_large_p():
    tables = entries = 0
    for k in range(1, 16, 2):
        # Divisibility in Z[p] by p(p^2+4). Build U_j and V_j
        # modulo p^3+4p as triples of coefficients in ascending order.
        def mul_p(t):
            return 0, t[0]-4*t[2], t[1]

        def plus(a, b):
            return tuple(i+j for i, j in zip(a, b))

        def window(a, b):
            for _ in range(2*k+2):
                a, b = b, plus(mul_p(b), a)
            return plus(plus(a, a), plus(plus(b, b), mul_p(b)))

        u = window((0, 0, 0), (1, 0, 0))
        v = window((2, 0, 0), (0, 1, 0))
        require(plus(v, mul_p(plus(v, u))) == (4, 4*k+8, 4), "remainder", k)

        for parity in (0, 1):
            rows = []
            # P-QT has degree at most 10 after division of the trace,
            # so the squared comparisons have degree at most 20.
            for x in range(21):
                p = 128 + parity + 2*x
                P, B, D, Q = parts(p, k)
                T = large_p_candidate(p, k)
                a = 10*(P-Q*T)+Q
                b = a + 8*Q
                rows.append((a, 100*B**2*D-a*a, b*b-100*B**2*D))
            for col in zip(*rows):
                entries += positive_table(col)
                tables += 1
            if k == 1:
                # T has degree four, so degree 24 suffices after substitution.
                rows = []
                for x in range(25):
                    p = 128 + parity + 2*x
                    T = large_p_candidate(p, k)
                    rows.append((T-1-3*p+1, determinant(p, k, T-1),
                                 -determinant(p, k, T)))
                for col in zip(*rows):
                    entries += positive_table(col)
                    tables += 1
    return tables, entries


def check_box():
    # Outside this box use the explicit error bound and quadratic norm.
    require(128**15 > 5*10**13*18**10, "large-p start")
    count = 0
    for p in range(1, 128):
        require(mass(p, 77)**2 > 5*10**13*p**21*78**10, "large-k start", p)
        for k in range(1, 77, 2):
            if mass(p, k)**2 > 5*10**13*p**21*(k+1)**10:
                continue
            T = threshold(p, k)
            require(determinant(p, k, T-1) > 0, "before", p, k, T)
            if p == k == 1:
                require(determinant(p, k, T) == 0, "tie")
                require(determinant(p, k, T+1) < 0, "after tie")
            else:
                require(determinant(p, k, T) < 0, "after", p, k, T)
                count += 1
    return count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--p", type=int, help="pattern length minus two")
    parser.add_argument("--k", type=int, help="positive odd column")
    args = parser.parse_args()
    if args.p is not None or args.k is not None:
        if args.p is None or args.k is None:
            parser.error("Supply both --p and --k.")
        T = threshold(args.p, args.k)
        print(f"First length with G<=1 is {T+1}.")
        print(f"First length with G<1 is {T+1+int(args.p == args.k == 1)}.")
        return
    tables, entries = check_large_p()
    print(f"Large p and small k: {tables} tables, {entries:,} Newton coefficients")
    print(f"Finite checks: {check_box():,} strict switches and one tie at n=25")


if __name__ == "__main__":
    main()
