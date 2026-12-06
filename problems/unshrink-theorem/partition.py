"""Construct a partition for nine targets >= 78 whose sum is a square."""
from math import isqrt
from pathlib import Path
import sys


def split_three(weights, targets):
    """Find disjoint subsets of sums x,y. All unused weights go to the third bin."""
    x, y, z = targets
    if sum(weights) != x + y + z:
        return None
    by_sum = [[] for _ in range(max(x, y) + 1)]
    by_sum[0].append(0)
    for i, w in enumerate(weights):
        for s in range(len(by_sum) - w - 1, -1, -1):
            by_sum[s + w].extend(mask | (1 << i) for mask in by_sum[s])
    for left in by_sum[x]:
        for right in by_sum[y]:
            if left & right:
                continue
            parts = [[], [], []]
            for i, w in enumerate(weights):
                bit = 1 << i
                parts[0 if left & bit else 1 if right & bit else 2].append(w)
            return parts
    return None


def partition(targets):
    if len(targets) != 9 or min(targets) < 78:
        raise ValueError("需要九个均不小于 78 的整数")
    total = sum(targets)
    m = isqrt(total)
    if m * m != total:
        raise ValueError("九个目标的和必须是完全平方数")
    residual = list(targets)
    groups = [[] for _ in residual]
    k = m
    while True:
        i = max(range(9), key=residual.__getitem__)
        w = 2 * k - 1
        if residual[i] < 78 + w:
            break
        residual[i] -= w
        groups[i].append(w)
        k -= 1

    order = sorted(range(9), key=residual.__getitem__)
    triples = [[residual[i] for i in order[j:j + 3]] for j in (0, 3, 6)]
    totals = list(map(sum, triples))
    full = (1 << k) - 1
    with Path(__file__).with_name(f"cover-{k}.txt").open(encoding="ascii") as stream:
        for line in stream:
            a, b = (int(field, 16) for field in line.split())
            if a & b or (a | b) & ~full:
                raise ValueError("证书中有重复或越界的奇数")
            bags = [[], [], []]
            for j in range(k):
                bit = 1 << j
                bags[0 if a & bit else 1 if b & bit else 2].append(2 * j + 1)
            if list(map(sum, bags)) != totals:
                continue
            splits = [split_three(bag, t) for bag, t in zip(bags, triples)]
            if any(parts is None for parts in splits):
                continue
            for block, parts in enumerate(splits):
                for j, part in enumerate(parts):
                    groups[order[3 * block + j]].extend(part)
            if list(map(sum, groups)) != list(targets) or sorted(
                w for group in groups for w in group
            ) != list(range(1, 2 * m, 2)):
                raise ArithmeticError("构造出的分组未通过逐项校验")
            return [sorted(group) for group in groups]
    raise ValueError("在证书中未找到分组")


if __name__ == "__main__":
    try:
        values = [int(value) for value in sys.argv[1:]]
        for value, group in zip(values, partition(values)):
            print(f"{value} = " + " + ".join(map(str, group)))
    except ValueError as exc:
        sys.exit(str(exc))
