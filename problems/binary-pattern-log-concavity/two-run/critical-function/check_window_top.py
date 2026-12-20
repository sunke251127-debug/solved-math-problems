"""The steepest finite contact regions in 251 <= p <= 2622."""
from check_window_peak import *

def main(jobs,lo=251,hi=2622):
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_top',d)
        def run(pars):
            p,P,W=pars
            mx=upper[W];mn=F(90,100)*high(p)
            k=239
            L=96
            assert mx>mn
            base=27
            assert F(base,base+1)>=F(20,21)
            end=1
            while mn*F(base+1,base)**end<mx:end+=1
            t=int(mx*S)
            assert mx*S==t
            cap=str(t//100000)+'.'+str(t%100000).zfill(5)
            s=f'{p} {P} {L} {k} {base} {cap} 0 {end} {end}\n'
            r=subprocess.run([str(exe)],input=s,capture_output=True,text=True)
            a=r.stdout.strip().split()
            try:
                r.check_returncode()
                assert a[:10]==['p',str(p),'k',str(L),str(k),'idx','0',str(end),'trials',str(count(p,k,L)*end)]
                assert sum(map(int,a[15:21]))+int(a[11])==int(a[9])
                holes=r.stderr.splitlines()
                assert len(holes)==int(a[11]) and len(holes)==len(set(holes))
                matches=0
                for row in holes:
                    w=row.split()
                    assert w[:2]==['bad',str(p)]
                    matches+=remaining(p,P,W,*map(int,w[2:6]))
                _,q,kk,n,z=byP[W]
                assert matches==int(p==q and P==W and L<=kk<=k)
            except Exception as err:
                print('diagnostic',s.strip(),W,r.stdout,r.stderr[:700],repr(err),flush=True)
                return pars,0,0
            print(p,P,W,'segments',a[9],'integer checks',len(holes),'contacts',matches,flush=True)
            return pars,int(a[9]),matches
        tasks=[(p,p,p) for p in range(hi,lo-1,-1)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            a=list(pool.map(run,tasks))
        bad=[p for p,t,m in a if not t]
        assert not bad,bad
        assert [p for p,t,m in a]==tasks
        print('PASS top',lo,hi,len(tasks),'groups',sum(t for p,t,m in a),'segments',sum(m for p,t,m in a),'contacts')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else [3]))
