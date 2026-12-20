"""All candidate contact zones at 47 <= p <= 250. Ordered endpoint exceptions
are discharged by the reverse-polynomial inequalities of window_upper.py.
"""
from check_window_direct import *
from window_upper import compare,rows,comb
byP={a[0]:a for a in table()}
def limit_peak(p):
    for a,b in [(50,520),(51,620),(52,700),(59,800),(64,605),(72,500),(83,432),(95,384),
                (129,355),(179,325),(250,300)]:
        if p<=a:return b
    return 280

def subfamilies(p):
    # (strongest reference, upper bound index). Every P in the
    # gap between the two indices is included by monotonicity.
    if p>=56:yield p,p
    a=35
    while a<=min(p,55):
        if p>=56 and upper[a]<upper[p]:break
        b=min(p,55,a+{52:6,53:3,54:0,55:0,56:0,57:1,58:4,59:4,60:4}.get(p,22))
        yield b,a
        a=b+1

def count(p,k,L):
    return sum(27*p*r//100 - (16*p*r+99)//100+1
               for i in range(L,k+1) for r in [i+1,i,i,i])

def remaining(p,P,W,dirs,k,N,idx):
    assert idx==0 and dirs==1 and k%2==0
    j=k+1;n=N+1
    a,q,i,h,z=byP[W]
    if (P,p,k,n)==(W,q,i,h):
        # This case is valid up to the ACTUAL root, not its decimal upper bound.
        assert (z+1)*45*21>=46*z*20
        return 1
    c=[comb(j-g,g)*P**(j-2*g) for g in range(j//2+1)]
    f=[rows(n,p,h) for h in (k,k+1,k+2)]
    sign,rev=compare(f,c,z+1,(n-1)//p,k,True)
    assert sign>0
    rev()
    return 0

def main(jobs,lo=47,hi=250):
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_peak',d)
        def run(pars):
            p,P,W=pars
            mx=upper[W];mn=F(94,100)*high(p)
            k=limit_peak(p)
            L=161 if p<=95 else 101
            assert mx>mn
            base=45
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
                assert sum(map(int,a[15:22]))+int(a[11])==int(a[9])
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
        tasks=[(p,P,W) for p in range(lo,hi+1) for P,W in subfamilies(p)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            a=list(pool.map(run,tasks))
        bad=[p for p,t,m in a if not t]
        assert not bad,bad
        assert [p for p,t,m in a]==tasks
        print('PASS peak',lo,hi,len(tasks),'groups',sum(t for p,t,m in a),'segments',sum(m for p,t,m in a),'contacts')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else [3]))
