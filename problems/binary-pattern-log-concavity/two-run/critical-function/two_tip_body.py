"""Independent bulk cover for p=4..54. See 15-body.md."""
from concurrent.futures import ThreadPoolExecutor
import sys
from grid_checks import compiled, evaluate


def blocks():
    for p in range(54, 3, -1):
        end = 2*p if p < 10 or p >= 30 else min(4*p,64)
        yield p,0,end


def main(jobs):
    assert 1 <= jobs <= 4
    with compiled("two_tip_body.cpp") as exe:
        def one(task):
            line = evaluate(exe,*task).strip()
            words = line.split()
            p,l,h = task
            assert words[:6] == ["PASS",str(p),"t",str(l),str(h),"leaves"]
            assert words[7::2] == ["calls","nodes","skip","margin"]
            assert int(words[6]) > 0 and float(words[-1]) > 0
            return line

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            leaves = calls = nodes = 0
            for i,line in enumerate(pool.map(one,blocks()),1):
                print(line,flush=True)
                fields = line.split()
                leaves += int(fields[6])
                calls += int(fields[8])
                nodes += int(fields[10])
            assert i==51
            print("PASS bulk 4..54, leaves",leaves,"calls",calls,"nodes",nodes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(sys.argv)<=2
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
