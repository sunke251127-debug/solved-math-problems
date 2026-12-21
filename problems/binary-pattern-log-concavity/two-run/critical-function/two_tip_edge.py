"""Near the lower support, small radii. See 15-edge.md."""
from concurrent.futures import ThreadPoolExecutor
import sys
from grid_checks import compiled, evaluate


def main(jobs):
    assert 1 <= jobs <= 4
    with compiled("two_tip_edge.cpp") as exe:
        def one(p):
            lines = evaluate(exe,p).strip().splitlines()
            assert len(lines) == 6
            for i,line in enumerate(lines):
                w = line.split()
                assert w[:5] == ["PASS",str(p),"hgroup",str(i),"leaves"]
                assert w[6::2] == ["pruned","depth","attempts","nodes","margin"]
                assert int(w[5]) > 0 and float(w[-1]) >= .003
            return lines

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            leaves = attempts = nodes = 0
            for lines in pool.map(one,range(4,10)):
                for line in lines:
                    print(line,flush=True)
                w = lines[-1].split()
                leaves += int(w[5])
                attempts += int(w[11])
                nodes += int(w[13])
            print("PASS small radii 4..9, leaves",leaves,"attempts",attempts,"nodes",nodes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    assert len(sys.argv)<=2
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
