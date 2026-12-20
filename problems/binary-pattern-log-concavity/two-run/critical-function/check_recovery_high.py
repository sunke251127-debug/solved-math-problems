"""Uniform column tail, including the region of minimum density."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os,sys

def verify(jobs):
    with TemporaryDirectory() as d:
        exe=Path(d)/("high.exe" if os.name=="nt" else "high")
        flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":flags.append("-Wl,--stack,33554432")
        run(flags+[str(Path(__file__).with_name("recovery_high.cpp")),"-o",str(exe)],check=True)
        def one(ab):
            a,b=ab
            r=run([str(exe),str(a),str(b)],capture_output=True,text=True)
            if r.returncode:
                print(a,r.stdout,r.stderr,flush=True);r.check_returncode()
            rows=[w.split() for w in r.stdout.splitlines()]
            assert [int(w[1]) for w in rows]==list(range(a,b))
            for p,i,c,n,l,m,w,t,h,z in rows:
                assert (p,c,l,w,h)==("panel","calls","leaves","worst","nodes") and 0<int(m)<=int(n) and float(t)>0 and int(z)>0
            print(r.stdout.strip(),flush=True)
            return rows
        blocks=[(i,i+1) for i in list(range(18,26))+list(range(127,25,-1))+list(range(18))]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows=sum(pool.map(one,blocks),[])
        assert sorted(int(w[1]) for w in rows)==list(range(128))
        print("PASS k>=240, lambda>=400, t=.35..128, re>=4 and re^2>=1/16, lambda<=10000 k",sum(int(w[5]) for w in rows),"boxes",sum(int(w[9]) for w in rows),"nodes")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 3)
