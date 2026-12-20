"""Bridge between the low and high columns, for the middle window."""
from check_window_high import *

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
    data='2624\n'+' '.join(str(ceil_weight(p)) for p in range(8,2625))+'\n'
    assert len(set(tasks))==len(tasks)
    for p in range(251,2623):assert F(ceil_weight(p),100000*p*p)<97
    assert 1+4*97*F(106,100)<min(F(1000,48)**2,F(960,47)**2)
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_bridge',d)
        def solve(x):
            line=' '.join(map(str,(*x[:7],-1,*x[7:])))+'\n'
            r=subprocess.run([str(exe)],input=data+line,capture_output=True,text=True)
            a=r.stdout.split()
            if r.returncode or a[:1]!=['PASS']:
                print('diagnostic',line.strip(),r.stdout,r.stderr,flush=True)
                return x,None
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
    print('PASS bridge',len(tasks),'charts, calls leaves nodes skips',*sums)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    check(int(sys.argv[1]) if len(sys.argv)>1 else 3)
