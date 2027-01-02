"""All candidate contact zones at 47 <= p <= 250. Ordered endpoint exceptions
are discharged by the reverse-polynomial inequalities of window_upper.py.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import subprocess
import sys
import tempfile

from check_window_direct import S, compile_binary, high, table, upper
from window_upper import compare,rows,comb
byP={a[0]:a for a in table()}
def limit_peak(p):
    for a,b in [(50,520),(51,620),(52,700),(59,800),(64,605),(72,500),(83,432),(95,384),
                (129,355),(179,325),(250,300)]:
        if p<=a:return b
    return 280

def subfamilies(p):
    # (strongest reference, upper bound index). Every P in the
    # gap between the two indices is included by monotonicity.
    if p>=56:yield p,p
    a=35
    while a<=min(p,55):
        if p>=56 and upper[a]<upper[p]:break
        b=min(p,55,a+{52:6,53:3,54:0,55:0,56:0,57:1,58:4,59:4,60:4}.get(p,22))
        yield b,a
        a=b+1

def count(p,k,L):
    return sum(27*p*r//100 - (16*p*r+99)//100+1
               for i in range(L,k+1) for r in [i+1,i,i,i])

def remaining(p,P,W,dirs,k,N,idx):
    assert idx==0 and dirs==1 and k%2==0
    j=k+1;n=N+1
    a,q,i,h,z=byP[W]
    if (P,p,k,n)==(W,q,i,h):
        # This case is valid up to the ACTUAL root, not its decimal upper bound.
        assert (z+1)*45*21>=46*z*20
        return 1
    c=[comb(j-g,g)*P**(j-2*g) for g in range(j//2+1)]
    f=[rows(n,p,h) for h in (k,k+1,k+2)]
    sign,rev=compare(f,c,z+1,(n-1)//p,k,True)
    assert sign>0
    rev()
    return 0


def run_band(name, jobs, lo, hi, tasks, limits):
    """Check each task, including any ambiguous comparisons left by C++."""
    with tempfile.TemporaryDirectory() as d:
        exe = compile_binary("window_" + name, d)

        def run(pars):
            p, P, W = pars
            L, k, base, fraction, bins = limits(p)
            mx, mn = upper[W], fraction * high(p)
            assert mx > mn and F(base, base+1) >= F(20, 21)
            end = 1
            while mn * F(base+1, base)**end < mx:
                end += 1
            t = int(mx * S)
            assert mx * S == t
            cap = f"{t // S}.{t % S:05d}"
            request = f"{p} {P} {L} {k} {base} {cap} 0 {end} {end}\n"
            r = subprocess.run([str(exe)], input=request, capture_output=True,
                               text=True, check=True)
            a = r.stdout.split()
            expected = count(p, k, L) * end
            assert a[:10] == ["p", str(p), "k", str(L), str(k), "idx", "0",
                              str(end), "trials", str(expected)], (pars, a[:10])
            assert a[10:15:2] == ["bad", "tight", "success"]
            assert a[15+bins] == "sec"
            assert sum(map(int, a[15:15+bins])) + int(a[11]) == expected
            holes = r.stderr.splitlines()
            assert len(holes) == int(a[11]) and len(holes) == len(set(holes)), pars
            matches = 0
            for row in holes:
                w = row.split()
                assert w[:2] == ["bad", str(p)], row
                matches += remaining(p, P, W, *map(int, w[2:6]))
            _, q, kk, _, _ = byP[W]
            assert matches == int(p == q and P == W and L <= kk <= k), pars
            print(p, P, W, "segments", expected, "integer checks", len(holes),
                  "contacts", matches, flush=True)
            return pars, expected, matches

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(run, tasks))
        assert all(t > 0 for _, t, _ in results)
        assert [p for p, _, _ in results] == tasks
        print("PASS", name, lo, hi, len(tasks), "groups",
              sum(t for _, t, _ in results), "segments",
              sum(m for _, _, m in results), "contacts")


def peak_limits(p):
    return (161 if p <= 95 else 101), limit_peak(p), 45, F(94, 100), 7


def main(jobs, lo=47, hi=250):
    tasks = [(p, P, W) for p in range(lo, hi+1) for P, W in subfamilies(p)]
    run_band("peak", jobs, lo, hi, tasks, peak_limits)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    main(*map(int, sys.argv[1:] or ["3"]))
