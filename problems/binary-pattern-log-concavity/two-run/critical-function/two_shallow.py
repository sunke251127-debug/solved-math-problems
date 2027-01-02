"""Small-tilt two-root comparison in 18-integrals.md."""
from concurrent.futures import ThreadPoolExecutor
import sys
from grid_checks import compiled,evaluate


def main(jobs):
    assert 1<=jobs<=8
    with compiled("two_shallow_start.cpp") as first,compiled("two_shallow.cpp") as rest:
        def one(p):
            lines=[]
            for i,exe in enumerate((rest,first)):
                line=evaluate(exe,p).strip()
                assert line.startswith(f"PASS p {p} initial {i} leaves ")
                lines.append(line)
            return lines
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for lines in pool.map(one,range(2,25)):
                for line in lines:
                    print(line,flush=True)
    print("PASS 23 modes, 46 covers, all four directions")


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
