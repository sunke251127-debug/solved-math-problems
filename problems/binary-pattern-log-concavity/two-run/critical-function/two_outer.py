"""Enclose the exterior of the inner band using actual modes 25..54."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import sys
from grid_checks import compiled, evaluate


def blocks():
    for i in range(6,34):
        for mode in range(3):
            for a,b in ([(25,33),(34,54)] if mode==0 else [(25,54)]):
                yield a,b,i,i+1,mode
    for i in range(34,64):
        yield 25,54,i,i+1,3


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
    with compiled("two_outer.cpp") as exe:
        def one(b):
            return b,report(b,evaluate(exe,*b))
        items=list(blocks())
        assert len(items)==142
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows=dict(pool.map(one,sorted(items,key=lambda b:min(abs(b[2]-13),abs(b[2]-22),64-b[2]))))
        for b in items:
            print(rows[b])
        print("PASS 142 panels, total nodes",sum(int(r.split()[-1]) for r in rows.values()))


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
