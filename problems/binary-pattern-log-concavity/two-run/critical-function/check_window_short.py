"""Narrow edge before the large-H Fourier comparison."""
from check_window_direct import *

def count(k):
    return sum(13*i//5 - (2*i+2+(d in (1,4)))+1
               for i in range(161,k+1) for d in range(1,5))

def main(jobs,lo=8,hi=29):
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_short',d)
        def run(p):
            mx=high(p)
            mn=max(841,p*p)
            k=799
            assert mx>=mn
            q=F(12,11);end=1
            while mn*q**end<mx:end+=1
            t=int(mx*10**5)
            assert mx*10**5==t
            cap=str(t//100000)+'.'+str(t%100000).zfill(5)
            s=f'{p} {p} 161 {k} 11 {cap} 0 {end} {end}\n'
            r=subprocess.run([str(exe)],input=s,capture_output=True,text=True)
            a=r.stdout.strip().split()
            if r.returncode or len(a)!=24 or int(a[11]):
                print('diagnostic',s.strip(),r.stdout,r.stderr[:600],flush=True)
            r.check_returncode()
            assert a[:10]==['p',str(p),'k','161',str(k),'idx','0',str(end),'trials',str(count(k)*end)]
            assert a[10:15]==['bad','0','tight','0','success'],(s,a)
            assert sum(map(int,a[15:22]))==int(a[9]) and len(a)==24
            text=' '.join(a[:22])
            print(text,flush=True)
            return p,int(a[9])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            a=list(pool.map(run,range(hi,lo-1,-1)))
        assert sorted(p for p,t in a)==list(range(lo,hi+1))
        print('PASS short',lo,hi,sum(t for p,t in a),'segments')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else [3]))
