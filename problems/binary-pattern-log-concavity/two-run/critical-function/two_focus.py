"""Exclude exterior strips for a short contact in the intermediate slope range."""
from concurrent.futures import ThreadPoolExecutor
import sys
from grid_checks import compiled, evaluate


def main(jobs):
    assert 1 <= jobs <= 6
    work = [(i,i+1,a,b,r,rr) for r,rr in ((88,124),(124,0))
            for a,b in ((0,800),(950,1000)) for i in range(8,20)]
    work.sort(key=lambda x: (abs(x[0]-13), x[2], x[4]))
    total = 0
    with compiled("two_focus_low.cpp") as low, compiled("two_focus_high.cpp") as high:
        def one(task):
            line = evaluate(low if task[4]==88 else high,*task).strip()
            f=line.split()
            assert f[:3] == ["PASS",str(task[0]),str(task[1])]
            assert f[3:9] == ["e",str(task[2]),str(task[3]),"r",str(task[4]),str(task[5])]
            assert f[9::2] == ["leaves","attempts","skip","margin"]
            assert int(f[10])+int(f[14])>0 and float(f[16])>0
            return line, int(f[10])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for line,n in pool.map(one, work):
                print(line,flush=True)
                total += n
    print("PASS panels",len(work),"leaves",total,"p>=55 k>=88 exterior")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 3)
