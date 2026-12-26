"""Reproduce the computations using packaged inputs with checks enabled.

    python -B -X utf8 reproduce.py                # core, no compiler
    python -B -X utf8 reproduce.py --full         # also rebuild C++17 and run the census
    python -B -X utf8 reproduce.py --slow         # also recompute all region catalogues
    python -B -X utf8 reproduce.py --lean         # also execute formal/check.py
No package installation, web access or write to the supplied data files.
"""
import argparse
import os
from pathlib import Path
import sys
import subprocess
import tempfile
import time

BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE/'code'))
sys.dont_write_bytecode=True

def call(argv,**kw):
    print('>', ' '.join(str(x) for x in argv),flush=True)
    return subprocess.run(argv,cwd=BASE,check=True,**kw)

def main():
    from rimcheck import check_book
    import json,gzip
    from chain import H,verify,chain
    from lattice import dec,canon
    from geometry import analyse
    import networkx
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true')
    p.add_argument('--slow',action='store_true')
    p.add_argument('--lean',action='store_true')
    p.add_argument('--compiler',default=os.environ.get('CXX','g++'))
    p.add_argument('--lean-bin',type=Path)
    p.add_argument('--mathlib',type=Path)
    args=p.parse_args()
    if not __debug__:raise RuntimeError('Keep assertion checks enabled. Do not use -O.')
    print('Python',sys.version.split()[0],'NetworkX',networkx.__version__,flush=True)
    start=time.perf_counter()
    def run(name,*options):
        call([sys.executable,'-B','-u','-X','utf8',name,*options])
    assert [H(k) for k in range(1,13)]==[1,13,22,31,40,49,57,66,75,84,92,101]
    for i in range(64):
        f=[(i>>j)&1 for j in range(6)]
        for c in (0,1):
            interior=sum(f[j]*f[j-1] for j in range(c,6,2))
            tips=sum(not any(f[t%6] for t in range(j-2,j+2)) for j in range(1-c,6,2))
            assert sum(f)+tips>=2+interior
    print('128 local tip inequalities PASS')
    for k in (1,2,3,4,5,6,7,8,9,10,11,12,29,50,99,100):
        for t in (0,1,3):
            a=verify(k,t)
            assert a['h']==H(k)+t and a['sources']==a['sinks']==k
    g=analyse(chain(7))
    assert g['h']==57 and g['m']==14 and g['F']==1 and g['u']==0
    print('Construction and decomposition PASS',flush=True)
    run('code/check14.py')
    run('code/independent.py','--k',*map(str,range(1,9)))
    run('code/recheck22.py')
    run('code/lean57.py')
    run('code/tiles.py')
    run('code/robust.py')
    run('tools/atlas.py')
    for q in (4,6,8,10,12):
        book=json.loads(gzip.decompress((BASE/'data'/f'rim{q}.json.gz').read_bytes()))
        got={canon(dec(s)):{int(k):v for k,v in h.items()} for s,h in book.items()}
        assert len(got)==len(book) and check_book(q,got)
        print('Two regional computations:',q,'terminals',len(book),'spectra agree',flush=True)
    run('code/catalogue.py')
    if args.full or args.slow:
        with tempfile.TemporaryDirectory(prefix='hexagons-') as d:
            def compile_one(name):
                out=Path(d)/(name+('.exe' if os.name=='nt' else ''))
                call([args.compiler,'-std=c++17','-O3',f'code/{name}.cpp','-o',out])
                return out
            checker=compile_one('graphcheck')
            census=compile_one('enumerate14')
            run('code/verifycat.py','--exe',checker)
            run('code/regenerate.py','--exe',checker)
            run('code/cuts.py','--exe',checker)
            run('code/short.py')
            output=call([census],capture_output=True)
            for text,f in [(output.stdout,'summary14.csv'),(output.stderr,'hard14.csv')]:
                assert text.decode('ascii').splitlines()==(BASE/'data'/f).read_text().splitlines(),f
                print(f,'reproduced',flush=True)
            run('code/stress.py','--exe',census)
            run('code/discrete.py','--exe',census)
            if args.slow:
                rim=compile_one('rim')
                run('code/rimcheck.py','--exe',rim,'--require-books')
                run('code/regions.py','--q','4','6','8','10','12')
    if args.lean:
        opts=[]
        if args.mathlib:opts+=['--mathlib',args.mathlib]
        if args.lean_bin:opts+=['--lean',args.lean_bin]
        run('formal/check.py',*opts)
    print('Checks passed. Time in seconds',round(time.perf_counter()-start,2),flush=True)

if __name__=='__main__':main()
