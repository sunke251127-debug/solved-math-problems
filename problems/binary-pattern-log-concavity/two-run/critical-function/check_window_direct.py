"""Full geometric interpolation on finite rows up to 160, small p."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from window_upper import table,S
from critical import critical
import sys,subprocess,tempfile,os

upper={a[0]:F(a[-1]+1,S) for a in table()}
def high(p):
    if p<=34:return F(-(-critical(p)[1][1]*10**5//1),10**5)
    return max(F(1169529),upper[p])
def cell_count(p,k,L=1):
    return sum(p*(3*(i+(d==1))+4) - (2*i+2+(d in (1,4))-(d<=2))
               for i in range(L,k+1) for d in range(1,5))
def compile_binary(name,d):
    src=Path(__file__).resolve().with_name(name+'.cpp')
    exe=Path(d)/('grid.exe' if os.name=='nt' else 'grid')
    cmd=['g++','-std=c++17','-O3','-ffp-contract=off','-fno-fast-math','-march=native']
    subprocess.run(cmd+[str(src),'-o',str(exe)],check=True)
    return exe
def main(jobs,lo=8,hi=95):
    with tempfile.TemporaryDirectory() as d:
        exe=compile_binary('window_direct',d)
        def run(p):
            mx=high(p)
            mn=max(841,p*p)
            k=160
            assert mx>=mn
            q=F(12,11);end=1
            while mn*q**end<mx:end+=1
            t=int(mx*10**5)
            assert mx*10**5==t
            cap=str(t//100000)+'.'+str(t%100000).zfill(5)
            s=f'{p} {p} 1 {k} 11 {cap} 0 {end} {end}\n'
            r=subprocess.run([str(exe)],input=s,capture_output=True,text=True)
            a=r.stdout.strip().split()
            if r.returncode or len(a)!=24 or int(a[11]):
                print('diagnostic',s.strip(),r.stdout,r.stderr[:600],flush=True)
            r.check_returncode()
            assert a[:10]==['p',str(p),'k','1',str(k),'idx','0',str(end),'trials',str(cell_count(p,k)*end)]
            assert a[10:15]==['bad','0','tight','0','success'],(s,a)
            assert sum(map(int,a[15:22]))==int(a[9]) and len(a)==24
            text=' '.join(a[:22])
            print(text,flush=True)
            return p,int(a[9])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            a=list(pool.map(run,range(hi,lo-1,-1)))
        assert sorted(p for p,t in a)==list(range(lo,hi+1))
        print('PASS direct',lo,hi,sum(t for p,t in a),'segments')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else [3]))
