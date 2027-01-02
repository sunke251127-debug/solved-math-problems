"""Drivers for independent interval certificates with matching output formats."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


@contextmanager
def compiled(source, stack_mb=32):
    if not __debug__:
        raise SystemExit("requires assertions")
    src = Path(__file__).resolve().with_name(source)
    with TemporaryDirectory() as folder:
        exe = Path(folder) / ("certificate.exe" if os.name == "nt" else "certificate")
        flags = ["g++", "-std=c++17", "-O3", "-ffp-contract=off", "-fno-fast-math"]
        if os.name == "nt":
            flags.append(f"-Wl,--stack,{stack_mb*1024**2}")
        run([*flags, str(src), "-o", str(exe)], check=True)
        yield exe


def evaluate(exe, *params):
    result = run([str(exe), *map(str, params)], capture_output=True, text=True)
    if result.returncode:
        print("UNRESOLVED", params, result.stdout, result.stderr, flush=True)
        result.check_returncode()
    return result.stdout


def grid(source, jobs, start, width, stack_mb=32):
    """The disjoint blocks must exhaust every score from start to 239."""
    with compiled(source, stack_mb) as exe:
        def one(block):
            a, b = block
            rows = [line.split() for line in evaluate(exe, a, b).splitlines()]
            assert [int(w[1]) for w in rows] == list(range(a, b+1))
            assert all(w[0] == "k" and w[6] == "leaves" and int(w[7]) > 0 for w in rows)
            print("checked", a, b, "boxes", sum(int(w[7]) for w in rows), flush=True)
            return rows

        blocks = [(i, min(i+width-1, 239)) for i in range(start, 240, width)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows = [w for block in pool.map(one, reversed(blocks)) for w in block]
        rows.sort(key=lambda w: int(w[1]))
        assert [int(w[1]) for w in rows] == list(range(start, 240))
        for w in rows:
            print(*w[:8])
        print(f"PASS {start}..239 cells", sum(int(w[7]) for w in rows))


def high(source, jobs):
    """Tile all 48 high-column panels, splitting more finely near 11.96."""
    with compiled(source) as exe:
        def one(block):
            t, h, i, j = block
            lines = evaluate(exe, 72, 108, 2, *block).splitlines()
            assert lines[-1].startswith(f"checked {t}..{h} far ")
            assert len(lines) == h-t+2
            for m, line in enumerate(lines[:-1], t):
                assert line.startswith(f"panel {m} [{i},{j}] cumulative ")
            leaves = int(lines[-2].split()[-1])
            assert leaves > 0
            print("PASS", block, "boxes", leaves, flush=True)
            return leaves

        work = []
        for i in range(14):
            if 4 <= i <= 9:
                work.extend((i, i, j, j+16) for j in range(0, 64, 16))
            elif i not in (11, 12):
                work.append((i, i, 0, 64))
        work.append((14, 47, 0, 64))
        ends = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 48, 64]
        for i, j in zip(ends, ends[1:]):
            work.extend([(11, 11, 64-j, 64-i), (12, 12, i, j)])
        tiles = [64*l+m for t, h, i, j in work for l in range(t, h+1) for m in range(i, j)]
        assert sorted(tiles) == list(range(48*64))
        work.sort(key=lambda w: abs(w[0]+(w[2]+w[3])/128-11.96))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS all panels; boxes", sum(pool.map(one, work)))


def far(source, jobs):
    """Cover the complement of the saddle band."""
    with compiled(source) as exe:
        def one(block):
            a, b = block
            output = evaluate(exe, a, b)
            row = output.split()
            assert row[:4] == ["PASS", str(a), str(b), "leaves"]
            assert int(row[4]) > 0 and float(row[-1]) > 0
            print(output.strip(), flush=True)
            return int(row[4])

        work = [(0, 64), (14*64, 48*64)]
        for a, b in ((64, 736), (800, 896)):
            work.extend((s, s+16) for s in range(a, b, 16))
        assert sorted(t for a, b in work for t in range(a, b)) == [*range(736), *range(800, 48*64)]
        work.sort(key=lambda q: abs(q[0]-768))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS far panels", len(work), "leaves", sum(pool.map(one, work)))


def saddle(source, jobs):
    with compiled(source) as exe:
        def one(g):
            output = evaluate(exe, g)
            row = output.split()
            assert row[:3] == ["PASS", "band", str(g)] and int(row[4]) == 2*int(row[6])-1
            print(output.strip(), flush=True)
            return int(row[6])

        run([str(exe), "24"], check=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS saddle k>=384 cells", sum(pool.map(one, range(24))))


def density_band(source, jobs, start, stop, label):
    """Check a complete disjoint cover of the 256 density panels."""
    blocks = [(j,j+1) for j in range(start, stop)]
    blocks.extend([(0,16), (16,32), (32,start), (stop,80),
                   (80,128), (128,192), (192,256), (256,257)])
    with compiled(source) as exe:
        def one(block):
            a, b = block
            output = evaluate(exe, a, b)
            rows = [line.split() for line in output.splitlines()]
            assert [int(w[1]) for w in rows] == list(range(max(1,a), b))
            for p, _, c, n, l, m, w, t, h, z in rows:
                assert (p,c,l,w,h) == ("panel","calls","leaves","worst","nodes")
                assert 0 < int(m) <= int(n) and float(t) > 0 and int(z) > 0
            print(output.strip(), flush=True)
            return rows

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows = [row for group in pool.map(one, blocks) for row in group]
        assert sorted(int(w[1]) for w in rows) == list(range(1,257))
        print("PASS k>=240,", label, sum(int(w[5]) for w in rows), "boxes",
              sum(int(w[9]) for w in rows), "nodes")
