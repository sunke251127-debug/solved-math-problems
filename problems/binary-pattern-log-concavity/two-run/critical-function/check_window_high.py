"""Uniform high-column cover for 8 <= p <= 2624. See 03-window-high.md.
Each line is a whole continuum, NOT a list of sample points.
"""
from check_window_direct import *
from check_window_wide import limit
from check_window_peak import limit_peak
import math
from functools import cache
from itertools import groupby

@cache
def ceil_weight(p):
    h=high(p)*100000
    assert int(h)==h
    return int(h)
def lower():
    for a,b in [(0.35,1),(1,3),(3,5),(5,7),(7,8),(8,9),(9,9.4),(9.4,9.8),(9.8,10)]:
        # 0<=v<=1024/8192. r>=160 and r e>=5; e>=.015.
        yield 8,8,1024,a,b,.015,1,5,0
def ends():
    # H<=2; beyond 64 the varying coordinate is H itself.
    yield 8,2624,160,20,64,0,1,0,0
    yield 8,2624,160,64,64,0,2,4,0
    # 2<=H<=4 for r>=800 and p<30.
    yield 8,8,800,16,32,0,1,3,0
    yield 9,29,800,18,64,0,1,3,0
def core():
    # low weights with a single common r bound
    for a,b in [(15,16),(17,18),(19,21),(22,26),(27,34),(35,46),(47,61),(62,83)]:
        yield a,b,160,10,20,0,1,1,0
    # all columns beyond limit(p)
    for a,b in [(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),
                (15,16),(17,18),(19,22),(23,26),(27,30),(31,34),(35,38),(39,42),(43,46)]:
        assert limit(a)==limit(b)
        lo=0 if a<15 else min((165*p*p*10**8)//ceil_weight(p) for p in range(a,b+1))/1000
        yield a,b,limit(a),10,20,lo,1,0,0
    for first in range(47,251):
        p=first
        if p==47 or limit(p)!=limit(p-1) or (p>=96 and p%40==0):
            b=p
            while b<250 and limit(b+1)==limit(p) and not (b+1>=96 and (b+1)%40==0):b+=1
            yield p,b,limit(p),10,20,0,.94,0,0
    for key,g in groupby(range(47,251),key=lambda p:(limit(p),limit_peak(p))):
        a=list(g)
        for i in range(0,len(a),10):
            z=a[i:i+10]
            yield min(z),max(z),key[0],10,20,.94,1,2,key[1]
def upper():
    for p in (251,281,321,377,451,551,701,951,1351,1901):
        nextp={251:281,281:321,321:377,377:451,451:551,551:701,701:951,951:1351,1351:1901,1901:2625}[p]
        yield p,nextp-1,240,10,20,0,1,0,0


def run_charts(kernel, jobs, tasks):
    data='2624\n'+' '.join(str(ceil_weight(p)) for p in range(8,2625))+'\n'
    assert len(set(tasks))==len(tasks)
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary(kernel, d)
        def solve(x):
            line=' '.join(map(str,(*x[:7],-1,*x[7:])))+'\n'
            r=subprocess.run([str(exe)],input=data+line,capture_output=True,text=True)
            a=r.stdout.split()
            if r.returncode or a[:1]!=['PASS']:
                print('diagnostic',line.strip(),r.stdout,r.stderr,flush=True)
                raise RuntimeError(f"Unresolved parameter region {x}")
            assert a.count('PASS')==1
            assert x[7]!=5 or a[1]=='independent'
            assert x[7]==5 or int(a[1])==x[7]
            assert float(a[-1])>0
            q=[int(a[a.index(s)+1]) for s in ('calls','leaves','nodes','skip')]
            assert q[0]>=q[1]>0 and q[2]>=256*q[1]
            print(line.strip(),'|',r.stdout.strip(),flush=True)
            return x,q
        with ThreadPoolExecutor(max_workers=jobs) as e:
            result=list(e.map(solve,tasks))
    assert [x for x,q in result if q]==tasks
    sums=[sum(q[i] for x,q in result) for i in range(4)]
    return sums

def main(jobs=3,groups='lower,ends,core,upper'):
    parts=dict(lower=lower,ends=ends,core=core,upper=upper)
    tasks=[x for f in groups.split(',') for x in parts[f]()]
    # lower bounds forced by all four tables
    for p in range(8,2625):
        c=F(ceil_weight(p),100000*p*p)
        assert 0<c<1006
        assert 1+4*c*F(106,100) <= F(1000,15)**2
        assert 1+4*c*F(106,100) <= F(limit(p),5)**2
    assert 1+4*165*F(106,100) < F(160,5)**2
    sums = run_charts("window_high", jobs, tasks)
    print('PASS high',groups,len(tasks),'charts, calls leaves nodes skips',*sums)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(int(sys.argv[1]) if len(sys.argv)>1 else 3,*sys.argv[2:])
