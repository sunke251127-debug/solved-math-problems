from functools import cache


def profiles(slots, total, low, high):
    if slots == 0:
        if total == 0:
            yield ()
        return
    first = max(low, total - (slots - 1) * high)
    last = min(high, total // slots)
    for value in range(first, last + 1):
        for tail in profiles(slots - 1, total - value, value, high):
            yield (value,) + tail


def check_layer(m):
    @cache
    def fewest(k, target):
        if target == 0:
            return 0
        if k == 0 or target < 0:
            return m + 1
        weight = 2 * k - 1
        return min(fewest(k - 1, target), 1 + fewest(k - 1, target - weight))

    @cache
    def choose(k, remaining):
        if k == 0:
            return 0 if not any(remaining) else None
        if sum(fewest(k, s) for s in remaining) > k:
            return None
        weight = 2 * k - 1
        candidates = {s for s in remaining if s >= weight}

        def priority(s):
            return (s != weight, fewest(k - 1, s - weight) - fewest(k, s), -s)

        for s in sorted(candidates, key=priority):
            rest = list(remaining)
            rest[rest.index(s)] -= weight
            if choose(k - 1, tuple(sorted(rest))) is not None:
                return s
        return None

    count = 0
    for targets in profiles(9, m * m, 78, 2 * m + 76):
        rest = list(targets)
        groups = [[] for _ in targets]
        for k in range(m, 0, -1):
            s = choose(k, tuple(sorted(rest)))
            assert s is not None, targets
            i = rest.index(s)
            groups[i].append(2 * k - 1)
            rest[i] -= 2 * k - 1
        assert tuple(map(sum, groups)) == targets
        assert sorted(w for g in groups for w in g) == list(range(1, 2 * m, 2))
        count += 1
    return count


@cache
def count_profiles(slots, total, cap):
    if total < 0 or total > slots * cap:
        return 0
    if total == 0:
        return 1
    if slots == 0 or cap == 0:
        return 0
    # 最大项小于 cap，或删去一个等于 cap 的最大项。
    return (count_profiles(slots, total, cap - 1)
            + count_profiles(slots - 1, total - cap, cap))


for m in (27, 36):
    print(m, check_layer(m))
middle = sum(count_profiles(9, m * m - 702, 2 * m - 2) for m in range(28, 36))
print(middle)
