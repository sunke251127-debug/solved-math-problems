"""Smoothed rows in the p>=6 proof. Same recurrence, new mass and row bounds."""
from concurrent.futures import ProcessPoolExecutor
from sys import argv
import direct354 as rows
from params435 import CAP,init,params,start,CUTOFF,core

def setup():
    init()
    rows.init=init
    rows.params=params
    rows.start=start
    rows.CAP=CAP
    assert rows.C==1000 and core.base.CAP==core.CAP==435
def job(p):
    setup()
    return rows.job(p)
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    setup()
    print("arithmetic","FLINT" if core.Poly else "Python",flush=True)
    with ProcessPoolExecutor(max_workers=int(argv[1]) if len(argv)>1 else 1) as pool:
        print("PASS direct p>=6 at 435",sum(pool.map(job,range(6,CUTOFF))))
