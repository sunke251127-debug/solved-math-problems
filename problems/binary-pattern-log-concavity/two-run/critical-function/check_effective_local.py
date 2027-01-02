"""Uniform lattice derivatives on [3k/16,31k/128], 114<=k<=383."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import argv
import os
def verify(jobs):
    with TemporaryDirectory() as d:
        exe=Path(d)/("shape.exe" if os.name=="nt" else "shape")
        flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":flags.append("-Wl,--stack,33554432")
        run(flags+[str(Path(__file__).with_name("effective_local.cpp")),"-o",str(exe)],check=True)
        def one(a):
            b=min(a+4,383)
            r=run([str(exe),str(a),str(b)],capture_output=True,text=True)
            if r.returncode:
                print(a,r.stdout,r.stderr,flush=True);r.check_returncode()
            rows=[w.split() for w in r.stdout.splitlines()]
            assert [int(w[1]) for w in rows]==list(range(a,b+1))
            for p,k,n,m,*vals in rows:
                k=int(k)
                assert p=="shape" and int(n)-int(m)==4*((31*k+31)//32-3*k//4)
                assert int(m)==0 and len(vals)==6
                x,y,z,t,lo,hi=map(float,vals)
                assert .0011<x<y<.0025 and 50<z<t<200 and 5<lo<hi<16
            print(r.stdout.strip(),flush=True)
            return sum(int(w[2]) for w in rows)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS 114..383 boxes",sum(pool.map(one,reversed(range(114,384,5)))))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify(int(argv[1]) if len(argv)>1 else 4)
