"""High-column comparison for t >= 6, H <= 2 and a separated root."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import sys
from grid_checks import compiled, evaluate


def blocks():
    for mode in range(2):
        yield 3,3,6,7,mode
        for i in range(6,48):
            yield i//2+1,24,i,i+1,mode


def report(block,output):
    a,b,i,j,m=block
    line=output.split()
    assert len(line)==17 and line[:7]==["PASS",str(a),str(b),"t",str(i),"mode",str(m)]
    assert line[7::2]==["leaves","calls","skip","nodes","margin"]
    assert int(line[8])>=0 and int(line[12])>=0 and int(line[8])+int(line[12])>0
    assert Q(line[16])>0 and int(line[14])>=0
    return " ".join(line[:15])


def main(jobs):
    assert 1<=jobs<=10
    with compiled("two_belt.cpp") as exe:
        def one(b):
            return b,report(b,evaluate(exe,*b))
        items=list(blocks())
        assert len(items)==86
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows=dict(pool.map(one,sorted(items,key=lambda b:min(abs(b[2]-16),abs(b[2]-19),abs(b[2]-13)))))
        for b in items:
            print(rows[b])
        print("PASS 86 panels, total nodes",sum(int(r.split()[-1]) for r in rows.values()))


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
