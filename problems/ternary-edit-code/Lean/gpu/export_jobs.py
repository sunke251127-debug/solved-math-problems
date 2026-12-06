"""Export Lean's finite inputs for the GPU matrix search and verify every entry."""

import argparse
import hashlib
from itertools import permutations, product
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def distance(left, right):
    row = list(range(len(right) + 1))
    for i, a in enumerate(left, start=1):
        new = [i]
        for j, b in enumerate(right, start=1):
            new.append(min(new[-1] + 1, row[j] + 1, row[j - 1] + (a != b)))
        row = new
    return row[-1]


def graph(length):
    words = list(product(range(3), repeat=length))
    rows = [0] * len(words)
    for i, w in enumerate(words):
        for j in range(i):
            if distance(w, words[j]) >= 3:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return rows


def corner(matrix):
    return matrix[0], matrix[1], matrix[3], matrix[4]


def representative(matrix):
    images = []
    for p in permutations(range(3)):
        for transpose in (False, True):
            def entry(i, j):
                row, col = (j, i) if transpose else (i, j)
                return matrix[3 * p[row] + p[col]]
            images.append(tuple(entry(i, j) for i in range(3) for j in range(3)))
    return min(images, key=corner)


def jobs():
    rows = [r for r in product(range(8), repeat=3) if sum(r) == 12]
    profiles = {5: set(), 6: set()}
    for a, b in product(rows, repeat=2):
        c = tuple(12 - x - y for x, y in zip(a, b))
        if min(c) < 0 or max(c) > 7:
            continue
        m = a + b + c
        if max(m) in profiles:
            profiles[max(m)].add(representative(m))
    skipped = {(0, 6, 6, d) for d in range(7)}
    skipped.update({(1, 5, 6, 1), (1, 5, 5, 2), (1, 5, 6, 2)})
    for m in sorted(profiles[6], key=corner):
        if corner(m) not in skipped:
            yield ("P", *m)
    for anchor in range(159, -1, -3):
        yield ("A", anchor, *([4] * 9))
    for m in sorted(profiles[5], key=corner):
        yield ("P", *m)


def cliques(rows, size):
    def extend(prefix, candidates, needed):
        if needed == 0:
            yield prefix
            return
        while candidates.bit_count() >= needed:
            bit = candidates & -candidates
            candidates ^= bit
            vertex = bit.bit_length() - 1
            yield from extend(prefix + (vertex,), candidates & rows[vertex], needed - 1)
    yield from extend((), (1 << len(rows)) - 1, size)


def fail(message):
    raise ValueError(message)


def verify(jobs_path, catalogue_path):
    six = graph(6)
    four = graph(4)
    for first, last in product(range(3), repeat=2):
        words = [243 * first + 3 * middle + last for middle in range(81)]
        for v, word in enumerate(words):
            for w, other in enumerate(words):
                if ((six[word] >> other) ^ (four[v] >> w)) & 1:
                    fail(f"middle-word numbering mismatch at {first} {last} {v} {w}")

    with jobs_path.open(encoding="ascii") as f:
        lines = (line.rstrip("\r\n") for line in f)
        if next(lines, None) != "TERNARY_EDIT_JOBS 1" or next(lines, None) != "WORDS 729":
            fail("invalid jobs header")
        for w, expected in enumerate(six):
            fields = next(lines, "").split()
            if fields[:2] != ["A", str(w)] or len(fields) != 14:
                fail(f"bad adjacency record {w}")
            if any(not re.fullmatch(r"[0-9a-f]{16}", s) for s in fields[2:]):
                fail(f"bad uint64 field in adjacency row {w}")
            actual = sum(int(s, 16) << (64 * i) for i, s in enumerate(fields[2:]))
            if actual != expected:
                changed = (actual ^ expected) & -(actual ^ expected)
                fail(f"adjacency mismatch at {w} {changed.bit_length() - 1}")
        work = list(jobs())
        if len(work) != 123 or next(lines, None) != f"JOBS {len(work)}":
            fail("incorrect matrix job count")
        for i, fields in enumerate(work):
            expected = " ".join(map(str, ("J", i, *fields)))
            if next(lines, None) != expected:
                fail(f"job order, matrix, or minimum anchor differs at J{i:03}")
        if next(lines, None) is not None:
            fail("unexpected data after jobs")

    counts = []
    with catalogue_path.open(encoding="ascii") as f:
        lines = (line.rstrip("\r\n") for line in f)
        if next(lines, None) != "TERNARY_EDIT_CATALOGUE 1" or next(lines, None) != "SIZES 8":
            fail("invalid catalogue header")
        for k in range(8):
            header = next(lines, "").split()
            if len(header) != 3 or header[:2] != ["K", str(k)]:
                fail(f"bad catalogue header for size {k}")
            expected_size = int(header[2])
            count = 0
            for i, mids in enumerate(cliques(four, k)):
                expected = " ".join(map(str, ("C", k, i, *mids)))
                if next(lines, None) != expected:
                    fail(f"four-word catalogue differs at size {k} index {i}")
                count += 1
            if count != expected_size:
                fail(f"wrong size-{k} catalogue count: {expected_size} vs {count}")
            counts.append(count)
        if next(lines, None) is not None:
            fail("unexpected data after catalogue")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=HERE)
    parser.add_argument("--check-only", action="store_true",
                        help="verify existing exports independently without invoking Lean")
    args = parser.parse_args()
    out = args.out_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    jobs_file, catalogue_file = out / "jobs.txt", out / "catalogue.txt"
    if args.check_only:
        counts = verify(jobs_file, catalogue_file)
    else:
        subprocess.run(["lake", "build", "EditCode.MatrixJobs", "EditCode.FourCatalogue"],
                       cwd=ROOT, check=True)
        with TemporaryDirectory(dir=out) as temp:
            temp_jobs = Path(temp) / jobs_file.name
            temp_catalogue = Path(temp) / catalogue_file.name
            subprocess.run(["lake", "env", "lean", "--run", str(HERE / "ExportJobs.lean"),
                            str(temp_jobs), str(temp_catalogue)], cwd=ROOT, check=True)
            counts = verify(temp_jobs, temp_catalogue)
            temp_jobs.replace(jobs_file)
            temp_catalogue.replace(catalogue_file)
    print("Checked 729 adjacency rows, 123 matrix jobs (69 profiles and 54 anchors), "
          f"and {sum(counts)} catalogue rows in sizes 0..7: {counts}")
    for path in (jobs_file, catalogue_file):
        print(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.name}")


if __name__ == "__main__":
    main()
