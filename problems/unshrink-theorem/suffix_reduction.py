"""Exact count for the reduction to seven paths by assigning a suffix of odds."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from math import comb


MINIMUM = 78
SEVEN_PATH_FLOOR = 56
SLOTS = 9


def pair_costs(m):
    """Smallest number of other paths needed to absorb a suffix, per target pair."""
    upper = 2 * m + 76
    odds = list(range(2 * m - 1, 0, -2))
    donors = SLOTS - 2
    # With t odd numbers in the two completed paths and at most seven in
    # other paths, their sum is at least t*(2*(m-7)-t) for t <= m-7.
    # More generally, at suffix length p remove its seven largest elements.
    longest = max(p for p in range(donors, m + 1)
                  if sum(odds[donors:p]) <= 2 * upper)
    options = []
    for size in range(2, longest + 1):
        if sum(odds[longest - size:longest]) > upper:
            break
        for subset in combinations(range(longest), size):
            target = sum(odds[i] for i in subset)
            if MINIMUM <= target <= upper:
                options.append((sum(1 << i for i in subset), size, target))
    costs = {}
    for i, (left, nleft, a) in enumerate(options):
        for j in range(i):
            right, nright, b = options[j]
            if left & right:
                continue
            used = left | right
            cost = used.bit_length() - nleft - nright
            if cost <= donors:
                key = min(a, b), max(a, b)
                costs[key] = min(costs.get(key, donors + 1), cost)
    return costs


def check_pair_costs(m, costs):
    """Independently assign every next odd to the first path, second path, or a donor."""
    upper = 2 * m + 76
    states = {(0, 0, 0)}
    direct = {}
    for weight in range(2 * m - 1, 0, -2):
        following = set()
        for a, b, q in states:
            if q < SLOTS - 2:
                following.add((a, b, q + 1))
            if a + weight <= upper:
                following.add((min(a + weight, b), max(a + weight, b), q))
            if b + weight <= upper:
                following.add((a, b + weight, q))
        for a, b, q in following:
            if a >= MINIMUM:
                direct[a, b] = min(direct.get((a, b), SLOTS), q)
        states = following
        if not states:
            break
    if direct != costs:
        raise RuntimeError(f"suffix cost disagreement at m={m}")


def direct_counts(m, costs):
    """Visit each nondecreasing profile, then inspect every pair of its coordinates."""
    upper = 2 * m + 76
    high = 2 * m - 1 + SEVEN_PATH_FLOOR
    def generate(n, lo, total, prefix):
        if n == 0:
            if not total:
                yield prefix
            return
        for a in range(max(lo, total - (n - 1) * upper), min(upper, total // n) + 1):
            yield from generate(n - 1, a, total - a, (*prefix, a))

    count_all = 0
    covered = 0
    for profile in generate(SLOTS, MINIMUM, m * m, ()):
        count_all += 1
        h = sum(a >= high for a in profile)
        if any(costs.get((a, b), SLOTS) <= h - (a >= high) - (b >= high)
               for a, b in combinations(profile, 2)):
            covered += 1
    return count_all, count_all - covered


def profile_count(m, costs):
    """Count all candidates and those avoiding the reduction."""
    cap = 2 * m - 2
    total = m * m - SLOTS * MINIMUM
    high = (2 * m - 1 + SEVEN_PATH_FLOOR) - MINIMUM
    # Coordinates are shifted down by MINIMUM from here on.
    all_counts = 0
    surviving = 0
    for nhigh in range(SLOTS + 1):
        if total < nhigh * high or total > nhigh * cap + (SLOTS - nhigh) * (high - 1):
            continue
        edges = []
        for (a, b), cost in costs.items():
            x, y = a - MINIMUM, b - MINIMUM
            if cost <= nhigh - (x >= high) - (y >= high):
                edges.append((x, y))
        vertices = sorted({v for edge in edges for v in edge})
        neighbors = {v: 0 for v in vertices}
        index = {v: i for i, v in enumerate(vertices)}
        for x, y in edges:
            neighbors[x] |= 1 << index[y]
            neighbors[y] |= 1 << index[x]

        # A coefficient block stores all counts for a sum in digits of base
        # 2**64.  The bound checks that shifts and additions have no carries.
        assert comb(cap + SLOTS, SLOTS) < 1 << 64
        mask = (1 << 64) - 1

        def ordinary(values):
            tables = [[0] * (nhigh + 1) for _ in range(SLOTS + 1)]
            tables[0][0] = 1
            for v in values:
                vh = int(v >= high)
                for n in range(1, SLOTS + 1):
                    for h in range(vh, min(n, nhigh) + 1):
                        tables[n][h] += tables[n - 1][h - vh] << (64 * v)
            return tables

        def coefficient(entry, power):
            return (entry >> (64 * power)) & mask

        all_counts += coefficient(ordinary(range(cap + 1))[SLOTS][nhigh], total)
        ordinary_counts = ordinary(v for v in range(cap + 1) if v not in index)

        @cache
        def count(available, n, h, target):
            if not available or not n:
                return coefficient(ordinary_counts[n][h], target)
            bit = available & -available
            v = vertices[bit.bit_length() - 1]
            rest = available ^ bit
            result = count(rest, n, h, target)
            blocked = neighbors[v]
            max_copies = 1 if blocked & bit else n
            for copies in range(1, min(n, max_copies) + 1):
                new_h = h - copies * (v >= high)
                new_n = n - copies
                new_target = target - copies * v
                if new_h < 0 or new_h > new_n or new_target < 0:
                    break
                result += count(rest & ~blocked, new_n, new_h, new_target)
            return result

        surviving += count((1 << len(vertices)) - 1, SLOTS, nhigh, total)
        count.cache_clear()
    return all_counts, surviving


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="check suffix search independently at every layer, "
                             "and exhaustively count the two end layers directly")
    args = parser.parse_args()
    for m in range(27, 37):
        costs = pair_costs(m)
        count_all, remaining = profile_count(m, costs)
        if args.check:
            check_pair_costs(m, costs)
            if m in (27, 36) and direct_counts(m, costs) != (count_all, remaining):
                raise RuntimeError(f"profile count disagreement at m={m}")
        print(m, count_all, count_all - remaining, remaining, flush=True)
