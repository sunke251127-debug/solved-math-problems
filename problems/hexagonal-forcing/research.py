"""Recheck the results beyond the minimum-size theorem.

    python -B -X utf8 research.py                   # examples, layered families, polynomials
    python -B -X utf8 research.py --local           # also prove local numerical tests twice
    python -B -X utf8 research.py --trees           # also regenerate the coordinate catalogues
    python -B -X utf8 research.py --graphs          # also rebuild and run C++17 graph verifiers
    python -B -X utf8 research.py --all             # all options, plus exploratory searches

For the main theorem run python -B -X utf8 formal/check.py --replay instead.
All files are read locally. No generated record replaces an input.
"""
from __future__ import annotations
import argparse,os,subprocess,sys,tempfile,time
from pathlib import Path

BASE=Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--compiler',default=os.environ.get('CXX','g++'))
    for opt in ('local','trees','graphs','explore','all'):
        p.add_argument('--'+opt,action='store_true')
    a=p.parse_args()
    if not __debug__:raise RuntimeError('Please keep Python asserts enabled.')
    start=time.monotonic()
    def call(cmd):
        print('>',*map(str,cmd),flush=True)
        subprocess.run(cmd,check=True,cwd=BASE)
    def run(name,*args):
        call([sys.executable,'-B','-u','-X','utf8','code/'+name+'.py',*args])
    print('Python',sys.version.split()[0],flush=True)
    with tempfile.TemporaryDirectory(prefix='check_hex_') as temp:
        cc=a.all or a.graphs
        def compile(name):
            exe=Path(temp)/(name+('.exe' if os.name=='nt' else ''))
            call([a.compiler,'-std=c++17','-O3','code/'+name+'.cpp','-o',exe])
            return exe
        opt=[]
        if cc:
            raw=compile('graphcheck')
            blocks=compile('blocks')
            opt=['--exe',raw]
            run('examples',*opt)
        run('layers',*opt)
        if cc:opt+=['--blocks',blocks]
        run('outer',*opt)
        run('offset',*(['--blocks',blocks] if cc else []))
        run('polynomial')
        if a.local or a.all:
            run('terminal')
            run('least')
            run('least_independent')
            run('multiplicity')
        if a.explore or a.all:
            run('footprint')
            run('junction')
            run('branch')
        if cc:
            run('blockcheck','--exe',blocks,'--earlier','--k','9','10','11','12')
        if a.trees or a.all:
            run('trees','compare','3','4','5','6','7','8')
            run('trees','check','9','10','11','12')
    print('Research checks PASS. Time in seconds',round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':main()
