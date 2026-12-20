"""Finite middle rows, except the cells in check_window_peak."""
from check_window_direct import *
from check_window_peak import count

def main(jobs,lo=96,hi=250):
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_middle',d)
        def run(p):
            mx=high(p)
            mn=max(841,p*p)
            k=160
            assert mx>=mn
            q=F(17,16);end=1
            while mn*q**end<mx:end+=1
            t=int(mx*10**5)
            assert mx*10**5==t
            cap=str(t//100000)+'.'+str(t%100000).zfill(5)
            s=f'{p} {p} 1 {k} 16 {cap} 0 {end} {end}\n'
            r=subprocess.run([str(exe)],input=s,capture_output=True,text=True)
            a=r.stdout.strip().split()
            if r.returncode or len(a)!=24 or int(a[11]):
                print('diagnostic',s.strip(),r.stdout,r.stderr[:600],flush=True)
            r.check_returncode()
            assert a[:10]==['p',str(p),'k','1',str(k),'idx','0',str(end),'trials',str(cell_count(p,k)*end-count(p,k,101))]
            assert a[10:15]==['bad','0','tight','0','success'],(s,a)
            assert sum(map(int,a[15:22]))==int(a[9]) and len(a)==24
            text=' '.join(a[:22])
            print(text,flush=True)
            return p,int(a[9])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            a=list(pool.map(run,range(hi,lo-1,-1)))
        assert sorted(p for p,t in a)==list(range(lo,hi+1))
        print('PASS middle',lo,hi,sum(t for p,t in a),'segments')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else [3]))
