"""Check every length and weight panel in the eight return windows."""
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from check_single_local import Trial, ref
from grid_checks import compiled, evaluate
from two_bounds import envelope

START = 198 * 8
END = 225 * 8
ROOT_FLOORS = (200, 208, 215, 223)


def check_shape(k, rows):
    total = 0
    pieces = list(range(START, END, 32))
    assert len(rows) == len(pieces)
    for i, row in zip(pieces, rows):
        column, a, b, boxes, splits, dl, dh, cl, ch, vl, vh = map(int, row[2:].split())
        assert (column, a, b) == (k, i, min(i+32, END))
        assert boxes - splits == (15*k + 15)//16 - 3*k//4
        assert 2500000 < dl < dh < 6000000
        assert 350000 < cl < ch < 2600000
        assert 100000 < vl < vh < 2300000
        total += boxes
    return total


def check_probes(k, trials):
    assert [(t.k, t.m, t.n) for t in trials] == [
        (k, i, i+4) for i in range(START, END, 4)]
    for t in trials:
        assert Q(19, 100) < Q(t.x, 1024*k) < Q(22, 100)
        assert t.s < Q(4, 1000)
        assert ref(k, t.m, t.n)[1] > Q(16, 10000)
        barrier = envelope((t.m+t.n)//2)
        assert t.compare(barrier, barrier, Q(38, 100000), Q(51, 100000))[1] < 0
    by_start = {t.m: t for t in trials}
    assert trials[0].endpoints()[0] > Q(8793, 10000)
    assert trials[-1].endpoints()[1] > Q(867, 1000)
    w = by_start[1600]
    assert w.top + w.width*w.h < Q(8793, 10000)
    r = ROOT_FLOORS[(k-116)//2] * 8
    a, b = by_start[r], by_start[r+4]
    assert a.top + a.width*a.h < ref(k, r, r)[0]
    assert b.endpoints()[1] > ref(k, r+8, r+8)[0]


def verify(k, lines):
    rows = lines.splitlines()
    assert all(s.startswith(("T ", "S ")) for s in rows)
    boxes = check_shape(k, [s for s in rows if s.startswith("S ")])
    trials = [Trial(s) for s in rows if s.startswith("T ")]
    check_probes(k, trials)
    return boxes, trials


def finish(outputs):
    gap, count, probes, prev = Q(1), 0, 0, None
    for k, output in enumerate(outputs, 116):
        boxes, trials = verify(k, output)
        count += boxes
        probes += len(trials)
        if prev is not None:
            for t, w in zip(trials, prev):
                gap = min(gap, t.compare(w.bot, w.top, w.l, w.h)[0])
        prev = trials
        print("K", k, "boxes", boxes, "trials", len(trials),
              "return in unit interval starting at", ROOT_FLOORS[(k-116)//2])
    assert k == 123 and gap > Q(74, 10**6)
    print("PASS K=116..123 boxes", count, "trials", probes,
          "adjacent gap > units 1e-6", int(gap * 10**6))


def main(jobs):
    with compiled("two_local.cpp") as exe:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            finish(pool.map(lambda k: evaluate(exe, k, k), range(116, 124)))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
