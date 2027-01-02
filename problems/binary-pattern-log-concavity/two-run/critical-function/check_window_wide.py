"""Large normalized weights, full-length finite rows in the low-to-moderate range."""
from check_window_direct import *

def limit(p):
    # Also used by the saddle cover.
    if p<=14:return 160
    if p<=18:return 210
    if p<=22:return 240
    if p<=26:return 275
    if p<=30:return 300
    if p<=38:return 335
    if p<=42:return 310
    if p<=46:return 288
    if p<=50:return 260
    if p<=54:return 238
    if p<=62:return 215
    if p<=72:return 190
    if p<=83:return 178
    return 160
def main(jobs,lo=15,hi=83):
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_direct',d)
        def run(p):
            top=high(p)
            if p>=47:top=min(top,F(94,100)*high(p))
            mn=p*p*165
            assert top>mn
            k=limit(p)
            base=17
            q=F(base+1,base);end=1
            while mn*q**end<top:end+=1
            t=-(-top*10**7//1)
            assert F(t,10**7)==top
            cap=str(t//10**7)+'.'+str(t%10**7).zfill(7)
            s=f'{p} {p} 161 {k} {base} {cap} 0 {end} {end}\n'
            r=subprocess.run([str(exe)],input=s,capture_output=True,text=True)
            a=r.stdout.strip().split()
            if r.returncode or len(a)!=24 or int(a[11]):
                print('diagnostic',s.strip(),r.stdout,r.stderr[:600],flush=True)
                return (p,0)
            assert a[:10]==['p',str(p),'k','161',str(k),'idx','0',str(end),'trials',str(cell_count(p,k,161)*end)]
            assert a[10:15]==['bad','0','tight','0','success'],(s,a)
            assert sum(map(int,a[15:22]))==int(a[9]) and len(a)==24
            print(' '.join(a[:22]),flush=True)
            return p,int(a[9])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            a=list(pool.map(run,sorted(range(lo,hi+1),key=lambda p:abs(p-35))))
        bad=[p for p,t in a if not t]
        assert not bad,bad
        assert sorted(p for p,t in a)==list(range(lo,hi+1))
        print('PASS wide',lo,hi,sum(t for p,t in a),'segments')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else [3]))
