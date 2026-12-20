"""Bridge between the low and high columns, for the middle window."""
import sys
from fractions import Fraction as F
from check_window_high import ceil_weight, run_charts

def charts():
    for a,b in [(.35,4),(4,7.9),(7.9,8.5),(8.5,9),(9,9.5),(9.5,10)]:
        yield 251,2622,96,a,b,.048,1,5,0
    yield 251,2622,96,15,64,0,1,0,0
    yield 251,2622,96,10,15,.90,1,2,240
    for a,b in [(10,11),(11,12),(12,13),(13,15)]:
        for u,v in [(0,.2),(.2,.5),(.5,.72)]:
            yield 251,2622,96,a,b,u,v,0,0
    for a,b in [(10,11),(11,11.7),(11.7,12.2),(12.2,12.7),(12.7,13.4),(13.4,15)]:
        for u,v in [(.72,.84),(.84,.9)]:
            yield 251,2622,96,a,b,u,v,0,0
def check(jobs=3):
    tasks=list(charts())
    for p in range(251,2623):assert F(ceil_weight(p),100000*p*p)<97
    assert 1+4*97*F(106,100)<min(F(1000,48)**2,F(960,47)**2)
    sums = run_charts("window_bridge", jobs, tasks)
    print('PASS bridge',len(tasks),'charts, calls leaves nodes skips',*sums)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    check(int(sys.argv[1]) if len(sys.argv)>1 else 3)
