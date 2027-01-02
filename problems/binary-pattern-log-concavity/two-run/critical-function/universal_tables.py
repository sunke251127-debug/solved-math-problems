"""Test all positive P,K at one finite horizon by sharing word counts.

Run python3 -B -E -S universal_tables.py M [--through N]. Return a
clearing pair (M,L), M <= L <= N, or report the unresolved parameters.
A clearing pair also covers every smaller horizon with the same L.
"""

import argparse
from collections import defaultdict

from alternation import (Gap, check, flat_test, limit, marks, merge,
                         observations, odd_test)
from interval_roots import intersect, positive


def parameters(M):
    for P in range(1, M - 1):
        for K in range(1, limit(P, M) + 1):
            yield P, K


def shared(n, upper):
    """Distribute failures over admissible parameters, in decreasing order.

    D(P,K,z) is nondecreasing in both P and K (FiniteAxisOrder.lean).
    Stop descending P on the first empty intersection. If that happens
    already at the highest P, all smaller K are also excluded.
    """
    for src, sq, gap in observations(n):
        for K in range(src.k, 0, -1):
            flat = positive(flat_test(K, sq, gap), 1, upper + 1)
            if not flat or flat[0][0] >= upper:
                break
            j = K + (K % 2 == 0)
            active = False
            for P in range(src.p, 0, -1):
                odd = positive(odd_test(P, j, sq, gap), 1, upper + 1)
                keep = False
                for left, right in intersect(flat, odd):
                    if left >= upper:
                        break
                    active = keep = True
                    yield (P, K), Gap(left, right, src, (left, right))
                if not keep:
                    break
            if not active:
                break


def diagonal(M, upper):
    """All failure intervals for n<=M. Missing parameter pairs have no gaps."""
    if M < 0 or upper < 0:
        raise ValueError("M and upper must be nonnegative")
    gaps = {}
    if upper > 1:
        for n in range(3, M + 1):
            new = defaultdict(list)
            for key, g in shared(n, upper):
                new[key].append(g)
            for key, rows in new.items():
                gaps[key] = merge([*gaps.get(key, ()), *rows])
    return dict(sorted(gaps.items()))


def resolve(M, N, tables):
    """For the diagonal horizon U=M, increase only the tests that need it."""
    if not 0 <= M <= N:
        raise ValueError("require 0 <= M <= N")
    last, pending = M, {}
    for (P, K), gaps in tables.items():
        m = marks(gaps, M, M)
        if len(m) < 2:
            continue
        if M < N:
            first, _, m = check(P, K, M, N, M)
            if first is not None:
                last = max(last, first)
                continue
        pending[P, K] = m
    return (None if pending else last), pending


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("M", type=int)
    parser.add_argument("--through", type=int, help="maximum comparison length, default M")
    args = parser.parse_args()
    M = args.M
    N = M if args.through is None else args.through
    if not 0 <= M <= N:
        parser.error("require 0 <= M <= N")
    tables = diagonal(M, M)
    total = sum(1 for _ in parameters(M))
    marked = sum(bool(marks(gaps, M, M)) for gaps in tables.values())
    first, pending = resolve(M, N, tables)
    print(f"M={M}, U={M}: {total} possible parameter pairs, "
          f"{len(tables)} with failures, {marked} with returns at length {M}.")
    if pending:
        print(f"No certificate through length {N}. Unresolved tests (P, K, marks):")
        for (P, K), m in pending.items():
            print(P, K, len(m))
    else:
        print(f"Cleared({M}, {first}). All P,K pass for every horizon up to {M} "
              f"with comparison length {first}.")
    print("This is a finite calculation. It does not settle unbounded horizons.")


if __name__ == "__main__":
    main()
