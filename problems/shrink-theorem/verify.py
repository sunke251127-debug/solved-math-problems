"""Count ascent sequences avoiding 0120 and 0121. Python 3.9+, standard library."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb


def block_shapes(max_smaller):
    """Count blocks without equal neighbours by (length, ascents), for fixed labels."""
    shapes = [{(1, 0): 1}]
    for _ in range(max_smaller):
        following = Counter()
        for (length, ascents), count in shapes[-1].items():
            following[length + 1, ascents] += (ascents + 1) * count
            descents = length - 1 - ascents
            if descents:
                following[length + 1, ascents + 1] += descents * count
            following[length + 2, ascents + 1] += length * count
        shapes.append(following)
    return shapes


def count_by_records(limit):
    shapes = block_shapes(max(0, (limit - 3) // 2))

    @cache
    def tail_sum(total, first, length):
        """Sum over block-start states (total, b), first <= b < total."""
        if length < 1 or first == total:
            return 0
        ways = tail_sum(total, first + 1, length)
        for smaller in range(min(first, length - 1) + 1):
            choose_labels = comb(first, smaller)
            for (size, rises), blocks in shapes[smaller].items():
                if size > length:
                    continue
                if size == length:
                    continuations = 1
                else:
                    continuations = tail_sum(total - smaller + rises,
                                             first - smaller, length - size)
                ways += choose_labels * blocks * continuations
        return ways

    # The only binary word of each positive length after contraction is 0101...
    primitive = [1] * (limit + 1)
    for length in range(1, limit + 1):
        for rises in range(1, (length - 1) // 2 + 1):
            after_one = length - 2 * rises
            primitive[length] += (tail_sum(rises, 0, after_one)
                                  + tail_sum(rises, 0, after_one - 1))

    return [1] + [
        sum(comb(length - 1, runs - 1) * primitive[runs]
            for runs in range(1, length + 1))
        for length in range(1, limit + 1)
    ]


def count_by_definition(limit):
    """Test the two possible fourth values of every earlier increasing triple."""
    counts = [1] + [0] * limit

    def extend(word, ascents):
        counts[len(word)] += 1
        if len(word) == limit:
            return
        forbidden = set()
        for low, middle, high in combinations(word, 3):
            if low < middle < high:
                forbidden.update((low, middle))
        for value in range(ascents + 2):
            if value not in forbidden:
                extend(word + (value,), ascents + (word[-1] < value))

    if limit:
        extend((0,), 0)
    return counts


def count_by_active_letters(limit):
    """Append one letter at a time, tracking the ordered set of legal values."""
    if limit == 0:
        return [1]
    counts = [1, 1]
    binary = Counter({(0, 0): 1})  # (ascents, last letter)
    tails = Counter()  # (number of legal letters, mask of legal letters already used)
    for _ in range(2, limit + 1):
        next_binary = Counter()
        next_tails = Counter()
        for (ascents, last), count in binary.items():
            next_binary[ascents, 0] += count
            next_binary[ascents + (last == 0), 1] += count
            for value in range(2, ascents + 2):
                # The first large value retires 0 and 1 and creates a new ascent.
                next_tails[ascents + 1, 1 << (value - 2)] += count
        for (width, active), count in tails.items():
            last_rank = (active & -active).bit_length() - 1
            retired = 0
            for rank in range(width):
                # A higher letter retires all previously used smaller letters.
                # Unused smaller letters remain legal, occupying the low zero bits.
                new_active = ((active >> rank) | 1) << (rank - retired)
                new_width = width - retired + (rank > last_rank)
                next_tails[new_width, new_active] += count
                retired += (active >> rank) & 1
        binary, tails = next_binary, next_tails
        counts.append(sum(binary.values()) + sum(tails.values()))
    return counts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, default=40, help="largest requested length")
    parser.add_argument("--brute", type=int, default=12,
                        help="check all lengths up to this bound directly (0 skips)")
    parser.add_argument("--active", type=int, default=0,
                        help="cross-check using individual letter transitions (0 skips)")
    args = parser.parse_args()
    if min(args.n, args.brute, args.active) < 0:
        parser.error("lengths must be nonnegative")
    counts = count_by_records(args.n)
    published = [1, 2, 5, 13, 34, 90, 244, 683, 1980, 5945, 18470]
    if counts[1:12] != published[:args.n]:
        raise AssertionError("disagreement with Table 1")
    if args.brute:
        end = min(args.n, args.brute)
        direct = count_by_definition(end)
        if direct != counts[:end + 1]:
            raise AssertionError((direct, counts[:end + 1]))
        print(f"Definition check passed through n={end}.")
    if args.active:
        end = min(args.n, args.active)
        for length, active_count in enumerate(count_by_active_letters(end)):
            if active_count != counts[length]:
                raise AssertionError((length, active_count, counts[length]))
        print(f"Active-letter check passed through n={end}.")
    for length, count in enumerate(counts):
        print(length, count)


if __name__ == "__main__":
    main()
