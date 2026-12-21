"""Translated coefficients and Hermite bounds over integer score columns 7..239."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
from subprocess import run
import sys,os

def main(jobs, source="recovery_finite.cpp", first=7):
    with TemporaryDirectory() as d:
        exe=Path(d)/("trans.exe" if os.name=="nt" else "trans")
        cmd=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":cmd.append("-Wl,--stack,67108864")
        run(cmd+[str(Path(__file__).with_name(source)),"-o",str(exe)],check=True)
        def test(k):
            p=run([str(exe),str(k),str(k)],capture_output=True,text=True)
            if p.returncode:
                print(k,p.stdout,p.stderr,flush=True)
                p.check_returncode()
            a,b,c,n,d,t=p.stdout.split()
            assert (a,c,d)==("k","calls","splits") and int(b)==k
            base=2*((k+2)//2+3*((k+1)//2))
            assert int(n)-int(t)==2*base
            print(p.stdout.strip(),flush=True)
            return int(n),int(t)+base
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            data=list(pool.map(test,range(239,first-1,-1)))
        assert len(data)==240-first
        print(f"PASS {first}..239 all directions, lambda>=400, endpoints",sum(q[0] for q in data),"intervals",sum(q[1] for q in data))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 3)
