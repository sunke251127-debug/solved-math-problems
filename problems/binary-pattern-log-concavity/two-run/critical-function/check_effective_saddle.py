"""Certified finite lattice estimates in the contact band, simultaneously for all k>=384."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import argv
import os
def verify(jobs):
    with TemporaryDirectory() as d:
        exe=Path(d)/("saddle.exe" if os.name=="nt" else "saddle")
        flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":flags.append("-Wl,--stack,33554432")
        run(flags+[str(Path(__file__).with_name("effective_saddle.cpp")),"-o",str(exe)],check=True)
        def one(g):
            r=run([str(exe),str(g)],capture_output=True,text=True)
            if r.returncode:
                print(g,r.stdout,r.stderr,flush=True);r.check_returncode()
            a=r.stdout.split()
            assert a[:3]==["PASS","band",str(g)] and int(a[4])==2*int(a[6])-1
            print(r.stdout.strip(),flush=True)
            return int(a[6])
        run([str(exe),"24"],check=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS saddle k>=384 cells",sum(pool.map(one,range(24))))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify(int(argv[1]) if len(argv)>1 else 3)
