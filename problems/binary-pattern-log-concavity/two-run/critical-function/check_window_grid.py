"""Spline enclosure on the remaining low columns."""
from check_window_direct import *
def limits():
    caps=[-(-upper[p]*(1<<35)//(p*p)) for p in range(251,2623)]
    assert 97*(1<<35)>caps[0]>caps[-1]>72*(1<<35)
    assert all(i>j for i,j in zip(caps,caps[1:]))
    return ' '.join(map(str,caps))+'\n'
def main(jobs=3,low=12,high=95):
    src=Path(__file__).resolve().with_name('window_grid.cpp')
    data=limits()
    assert 12<=low<=high<=95
    with tempfile.TemporaryDirectory() as d:
        def build(small):
            exe=Path(d)/(('small' if small else 'large')+('.exe' if os.name=='nt' else ''))
            cmd=['g++','-std=c++17','-O3','-ffp-contract=off','-fno-fast-math','-march=native']
            if os.name=='nt':cmd+=['-Wl,--stack,67108864']
            if small:cmd+=['-DSMALLCOL']
            subprocess.run(cmd+[str(src),'-o',str(exe)],check=True)
            return str(exe)
        modes={a:build(a) for a in set(i<=16 for i in range(low,high+1))}
        def run(k):
            p=subprocess.run([modes[k<=16],str(k),str(k)],input=data,text=True,capture_output=True)
            if p.returncode:
                print('diagnostic',k,p.stdout,p.stderr,flush=True)
                return k,0
            w=p.stdout.split()
            assert w[:2]==['k',str(k)] and w[6]=='leaves' and int(w[7])>0
            print(*w,flush=True)
            return k,int(w[7])
        tasks=sorted(range(low,high+1),key=lambda k:((-1 if k in [12,16,17,53,84,94,95] else 0),-k))
        with ThreadPoolExecutor(max_workers=jobs) as e:rows=list(e.map(run,tasks))
        assert [k for k,q in rows if q]==tasks
        print('PASS grid',low,high,'cells',sum(q for k,q in rows))
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*map(int,sys.argv[1:]))
