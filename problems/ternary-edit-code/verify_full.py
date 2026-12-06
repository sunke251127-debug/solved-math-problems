"""Check both 35-word witnesses, rebuild both searches and exhaust the 36-word cases.

Requires Python 3.9+ and g++ with C++17 support. Typical usage:
    python verify_full.py --witness-only
    python verify_full.py --workers 4
All compiled files are placed in a temporary directory.
"""
import argparse
import os
import re
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def checked(condition, message):
    if not condition:
        raise RuntimeError(message)


def distance(x, y):
    previous = list(range(len(y) + 1))
    for i, a in enumerate(x, 1):
        row = [i]
        for j, b in enumerate(y, 1):
            row.append(min(row[-1] + 1, previous[j] + 1,
                           previous[j - 1] + (a != b)))
        previous = row
    return previous[-1]


def command(*args):
    result = subprocess.run(list(map(str, args)), text=True, capture_output=True)
    checked(result.returncode == 0, (args, result.returncode, result.stderr, result.stdout))
    return result.stdout


def field(output, name):
    match = re.search(r"\b" + name + r"=(\d+)\b", output)
    checked(match, (name, output))
    return int(match.group(1))


def verify_witnesses():
    expected = {
        "local_seed35.txt": {3: 268, 4: 221, 5: 80, 6: 26},
        "prefix35.txt": {3: 270, 4: 207, 5: 97, 6: 21},
    }
    for name, histogram in expected.items():
        words = (ROOT / name).read_text(encoding="ascii").split()
        checked(len(words) == len(set(words)) == 35 and
                all(re.fullmatch("[012]{6}", w) for w in words), f"invalid witness in {name}")
        distances = Counter(distance(x, y) for x, y in combinations(words, 2))
        checked(distances == histogram, (name, distances))
        print(f"{name}: 35 words verified, distances = {dict(sorted(distances.items()))}", flush=True)


def verify(workers):
    witness = ROOT / "local_seed35.txt"
    with tempfile.TemporaryDirectory(prefix="ternary-edit-") as tmp:
        def build(stem):
            out = Path(tmp) / (stem + (".exe" if os.name == "nt" else ""))
            command("g++", "-std=c++17", "-O3", "-march=native", ROOT / (stem + ".cpp"), "-o", out)
            return out

        prefix = build("prefix")
        cells = build("symmetry_balanced")
        output = command(cells, "--check", witness)
        checked("positive_control=35 words recovered" in output, output)
        output = command(prefix, 16, 36, 1, 0, "census")
        checked(field(output, "tails") == 0 and "result=COUNTED" in output, output)
        print("Five-letter 16-word sections = 0", flush=True)

        with ThreadPoolExecutor(workers) as pool:
            for k, tails, reps in [(15, 78, 39), (14, 5628, 2814), (13, 821520, 410768)]:
                n = workers if k == 13 else 1
                results = list(pool.map(lambda i: command(prefix, k, 36, n, i), range(n)))
                for i, output in enumerate(results):
                    checked("result=EXHAUSTED" in output and field(output, "tails") == tails
                            and field(output, "representatives") == reps and field(output, "shards") == n
                            and field(output, "shard") == i, output)
                total = sum(field(output, "tested") for output in results)
                checked(total == reps, (k, total, reps))
                print(f"First-symbol section {k}: {total} representatives, exhausted", flush=True)

            for cap, raw, classes in [(7, 810, 108), (6, 351, 64), (5, 54, 15), (4, 1, 1)]:
                n = workers if cap in (4, 5) else 1
                results = list(pool.map(lambda i: command(cells, cap, n, i), range(n)))
                for i, output in enumerate(results):
                    checked(f"EXHAUSTED max_cell={cap} shards={n} shard={i} " in output
                            and field(output, "profiles") == raw and field(output, "classes") == classes, output)
                print(f"Maximum endpoint cell {cap}: {raw} matrices, {classes} representatives, exhausted",
                      flush=True)
    print("All cases passed. E_3(6,3) = 35.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--witness-only", action="store_true",
                        help="use Python alone to check all pairs in both 35-word codes")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    verify_witnesses()
    if not args.witness_only:
        verify(args.workers)
