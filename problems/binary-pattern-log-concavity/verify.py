"""Verify the binary-pattern counts and finite instances of the proof lemmas."""

import argparse
from itertools import product
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def tilings(r, m):
    return choose(m, r - m)


def entry(n, r, s):
    return sum(tilings(r, m) * choose(n - m, s)
               for m in range((r + 1) // 2, min(r, n) + 1))


def literal_counts(n):
    counts = [0] * (n + 1)
    for prefix in product("01", repeat=n - 1):
        word = "".join(prefix) + "1"
        k = sum(word.startswith("10", i) or word.startswith("011", i)
                for i in range(n))
        counts[k] += 1
    return counts


def word_rows(limit):
    """Append one bit, retaining the suffix needed to detect 10 and 011."""
    ends_zero = [1, 0]
    ends_zero_one = [0, 0]
    other_ends_one = [1, 0]
    for _ in range(limit):
        ends_one = [a + b for a, b in zip(ends_zero_one, other_ends_one)]
        yield ends_one
        next_zero = ends_zero + [0]
        next_other_one = other_ends_one + [0]
        for k, count in enumerate(ends_one):
            next_zero[k + 1] += count  # Appending 0 completes 10.
            next_other_one[k + 1] += ends_zero_one[k]  # Appending 1 completes 011.
        ends_zero_one = ends_zero + [0]
        ends_zero, other_ends_one = next_zero, next_other_one


def truncation_bounds(max_index):
    """Return the numerator and denominator of the sharp bound for each cutoff."""
    fib = [0, 1]
    while len(fib) <= max_index + 4:
        fib.append(fib[-1] + fib[-2])
    bounds = {}
    for r in range(1, max_index + 1):
        j = r if r % 2 else r + 1
        denominator = fib[j + 3] ** 2
        numerator = denominator - j
        if r > 1:
            prev_numerator, prev_denominator = bounds[r - 1]
            increase = numerator * prev_denominator - prev_numerator * denominator
            assert increase >= 0 and (increase == 0) == (r % 2 == 1), ("cutoff ordering", r)
        bounds[r] = numerator, denominator
    return bounds


def recurrence_rows(limit):
    older, previous, current = [1], [2], [2, 2]
    yield from (older, previous, current)[:limit]
    for _ in range(4, limit + 1):
        row = [0] * max(len(current), len(previous) + 1, len(older) + 2)
        for i, value in enumerate(current):
            row[i] += 2 * value
        for i, value in enumerate(previous):
            row[i] -= value
            row[i + 1] += value
        for i, value in enumerate(older):
            row[i + 1] -= value
            row[i + 2] += value
        while row[-1] == 0:
            row.pop()
        yield row
        older, previous, current = previous, current, row


def check_rows(limit):
    bounds = truncation_bounds(max(5, (2 * limit - 2) // 3))
    assert bounds[1] == (8, 9)
    assert bounds[2] == bounds[3] == (61, 64)
    assert bounds[4] == bounds[5] == (436, 441)
    bit_counts = word_rows(min(limit, 200))
    quantitative_cases = 0
    tail_cases = 0
    even_cases = 0
    equality_cases = 0
    for n, row in enumerate(recurrence_rows(limit), 1):
        degree = (2 * n - 2) // 3
        assert len(row) == degree + 1, ("support", n)
        assert all(x > 0 for x in row) and sum(row) == 2 ** (n - 1), n
        padded = row + [0] * (n + 1 - len(row))
        if n <= 200:
            assert next(bit_counts) == padded, ("bit recurrence", n)
        for k in range(1, n + 1):
            center_sq = padded[k] ** 2
            right = padded[k + 1] if k < n else 0
            gap = center_sq - padded[k - 1] * right
            if k <= degree:
                # Every cutoff r <= k has a bound at most the one at r = k.
                numerator, denominator = bounds[k]
                assert denominator * (k + 1) * gap > numerator * center_sq, ("cutoff bound", n, k)
                assert 9 * (k + 1) * gap > 8 * center_sq, ("optimal bound", n, k)
                quantitative_cases += 1
                if k >= 2:
                    assert 64 * (k + 1) * gap > 61 * center_sq, ("bound excluding k=1", n, k)
                    tail_cases += 1
                if k % 2 == 0:
                    assert (k + 1) * gap > center_sq, ("even-index bound", n, k)
                    even_cases += 1
                elif k >= 5:
                    assert 25 * (k + 1) * gap > 24 * center_sq, ("odd-index separation", n, k)
            else:
                assert gap == 0, ("equality", n, k)
                equality_cases += 1
        if n <= 15:
            assert literal_counts(n) == padded, ("words", n)
        if n <= 80:
            assert [entry(n, k + 2, k) for k in range(n + 1)] == padded, ("sum", n)
        if n >= 4:
            assert row[0] == 2 and row[1] == 3 * n - 7, ("sharpness", n)
            assert 2 * row[2] == 5 * n**2 - 35 * n + 62, ("sharpness", n)
        if n >= 6:
            t = n - 6
            third_sq = row[3] ** 2
            fourth = padded[4]
            residual = 3 * (195 * third_sq - 256 * row[2] * fourth)
            certificate = (2440 * t**5 + 16689 * t**4 + 38416 * t**3
                           + 38718 * t**2 + 24424 * t + 5265)
            assert residual == certificate, ("third-column certificate", n)
    print(f"Literal word counts through n={min(15, limit)}")
    print(f"Bit-by-bit counts through n={min(200, limit)}")
    print(f"Single-sum formula through n={min(80, limit)}")
    print(f"All Fibonacci cutoff bounds through n={limit}: {quantitative_cases} positive-support cases")
    print(f"Sharp 8/9 bound through n={limit}: {quantitative_cases} positive-support cases")
    print(f"Sharp 61/64 bound through n={limit}: {tail_cases} cases with k >= 2")
    print(f"Stronger even-index bound through n={limit}: {even_cases} cases")
    print(f"Equality beyond the support through k=n: {equality_cases} cases")


def check_cutoff_weights(max_h):
    fib = [0, 1]
    for _ in range(2 * max_h):
        fib.append(fib[-1] + fib[-2])
    for h in range(1, max_h + 1):
        weights = [choose(h + i, h - 1 - i) for i in range(h)]
        assert sum(weights) == fib[2 * h], ("odd tiling row", h)
        if h >= 2:
            k = 2 * h - 3
            # The leading coefficients in three adjacent columns give the odd-column limit.
            assert fib[k + 2] * fib[k + 4] == fib[k + 3] ** 2 + 1, ("odd-column Cassini", k)
    print(f"Odd tiling weights and fixed-column Cassini identities through h={max_h}")


def check_shells(max_r):
    for r in range(1, max_r + 1):
        for length in range(2 * r + 1):
            total = 0
            positive_seen = False
            for i in range(length // 2 + 1):
                j = length - i
                delta = tilings(r, i) * tilings(r, j) - tilings(r - 1, i) * tilings(r + 1, j)
                if i != j:
                    delta += tilings(r, j) * tilings(r, i) - tilings(r - 1, j) * tilings(r + 1, i)
                assert delta >= 0 or not positive_seen, ("sign", r, length, i)
                positive_seen |= delta > 0
                total += delta
            expected = (-1) ** r if length == r else 0
            assert total == expected, ("Cassini", r, length)
    print(f"Cassini shell sums and sign changes through r={max_r}")


def check_matrix(max_n):
    for n in range(1, max_n + 1):
        matrix = [[entry(n, r, s) for s in range(n + 1)] for r in range(n + 1)]
        for r in range(n):
            for s in range(n):
                assert matrix[r][s] * matrix[r + 1][s + 1] <= matrix[r + 1][s] * matrix[r][s + 1], ("TP2", n, r, s)
        for r in range(1, n):
            degree = n - (r + 1) // 2
            for s, value in enumerate(matrix[r]):
                lower = choose(n - r // 2, s) * choose(degree, s)
                delta = value ** 2 - matrix[r - 1][s] * matrix[r + 1][s]
                assert delta >= (-1) ** r * lower, ("weighted Cassini", n, r, s)
                if 0 < s < degree:
                    product_outer = matrix[r][s - 1] * matrix[r][s + 1]
                    assert product_outer * (s + 1) * (degree - s + 1) <= value ** 2 * s * (degree - s), ("Newton", n, r, s)
    print(f"Weighted Cassini, reverse TP2 and Newton inequalities through n={max_n}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=1000, help="row verification limit (default: 1000)")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so verification assertions are active")
    if args.max_n < 1:
        parser.error("--max-n must be positive")
    check_rows(args.max_n)
    check_cutoff_weights(100)
    check_shells(80)
    check_matrix(35)
