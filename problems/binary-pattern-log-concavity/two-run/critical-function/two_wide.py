"""Small e at 6 <= t <= min(2p,16). See 23-wide.md."""
from concurrent.futures import ThreadPoolExecutor
import sys
from grid_checks import compiled, evaluate


def main(jobs):
    assert 1<=jobs<=8
    with compiled("two_wide.cpp") as exe:
        def one(p):
            line=evaluate(exe,p).strip()
            assert line.startswith(f"PASS p {p} leaves ")
            return line
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line in pool.map(one,range(4,25)):
                print(line,flush=True)
    print("PASS 21 modes, both parities, all four directions")


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
