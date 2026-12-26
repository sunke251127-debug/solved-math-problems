"""Four directions on the short-string side of the shifted saddle."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import sys
from grid_checks import compiled, evaluate


def main(jobs, modes=(3,*range(5,25))):
    assert 1<=jobs<=8
    with compiled("two_cone.cpp") as exe:
        def one(pair):
            p,mode=pair
            line=evaluate(exe,p,mode).split()
            assert len(line)==16 and line[:4]==["PASS",str(p),"rot",str(mode)]
            assert line[4::2]==["pass","calls","depth","nodes","direct","margin"]
            assert int(line[5])>0 and Q(line[-1])>0
            return " ".join(line[:14])
        pairs=[(p,mode) for p in modes for mode in range(2)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            out=list(pool.map(one,pairs))
        for line in out:
            print(line)
        print("PASS",len(out),"panels, leaves",sum(int(v.split()[5]) for v in out),
              "nodes",sum(int(v.split()[11]) for v in out))


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
