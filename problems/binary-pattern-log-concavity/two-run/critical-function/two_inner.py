"""Saddle polynomials for the small actual modes, see 21-model.md."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from fractions import Fraction as F
from pathlib import Path
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory
import sys
from grid_checks import compiled, evaluate


def polynomial(stream, shape, size, moments, weights):
    H, T, Q, E = shape
    cols = [[0] * s for s in shape]
    for h in range(H):
        for t in range(T):
            data = stream.read(32 * Q * E)
            assert len(data) == 32 * Q * E
            for i, values in enumerate(iter_unpack("=4q", data)):
                x = max(map(abs, values))
                if x:
                    q, e = divmod(i, E)
                    for col, k in zip(cols, (h,t,q,e), strict=True):
                        col[k] += x
    den = 1 << 60
    assert sum(cols[0]) < F(size) * den
    for a,b,r,col in zip(moments, weights, ("3.25","1.4","1.1236","1.5"), cols, strict=True):
        assert sum(i*i*x for i,x in enumerate(col)) < F(a) * den
        assert sum(F(r)**i*x for i,x in enumerate(col)) < F(b) * den


@contextmanager
def make_inner():
    with TemporaryDirectory() as directory:
        file = Path(directory) / "inner.bin"
        with compiled("two_inner_fit.cpp") as exe:
            run([str(exe), str(file)], capture_output=True, check=True)
        with file.open("rb") as stream:
            polynomial(stream,(10,29,196,92),"2.30",(".46",".89",".09","2.04"),(4,3,3,80000))
            polynomial(stream,(6,10,40,26),".67",(".013",".17",".004",".42"),(1,1,1,1))
            assert not stream.read(1)
        yield file


def certify(file, jobs):
    with compiled("two_inner_check.cpp") as exe:
        def one(i):
            row = evaluate(exe, file, i, i+1).strip()
            w = row.split()
            assert len(w) == 16 and w[:3] == ["Panel", str(i), "G"]
            assert w[4:12:2][:2] == ["I", "span"] and w[9:12:2] == ["max", "where"]
            assert F(0) <= F(w[3]) < F("9e-13") and 0 <= F(w[5]) < F("9e-8"), row
            assert F(".242") < F(w[7]) < F(w[8]) < F(".66") and 0 < F(w[10]) < F("2.25"), row
            return f"PASS panel {i} absolute residuals < 1e-12 1e-7"
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line in pool.map(one,range(40)):
                print(line,flush=True)
    print("PASS 40 x 142 x 412 x 135, four directions")


def compare(file):
    with compiled("two_inner_compare.cpp") as exe:
        for i in range(4):
            data = evaluate(exe, file, i).strip().splitlines()
            assert len(data) == 36
            expect = [(d,g,s) for mode in ((-1,1),(0,)) for d in range(4)
                      for g in range(3) for s in mode]
            for line,(d,g,s) in zip(data,expect,strict=True):
                assert line.startswith(f"PASS dir {d} g {g} side {s} cells ")
            boxes = sum(int(line.split()[8]) for line in data)
            print(f"PASS polynomial panel {i} four directions cells {boxes}",flush=True)


def main(jobs):
    assert 1 <= jobs <= 8
    with compiled("two_inner_domain.cpp") as exe:
        rows = evaluate(exe).strip().splitlines()
        assert len(rows) == 4 and all(row.startswith("PASS ") for row in rows)
        for row in rows: print(row,flush=True)
    with make_inner() as file:
        print("PASS integer coefficients",flush=True)
        certify(file,jobs)
        compare(file)


if __name__ == "__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
