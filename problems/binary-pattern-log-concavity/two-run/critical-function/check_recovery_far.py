"""Fourth short-string estimate for the large-column recovery proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import os
from discrete_small import short
def main():
    short(400)
    with TemporaryDirectory() as name:
        exe=Path(name)/("far.exe" if os.name=="nt" else "far")
        flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":flags.append("-Wl,--stack,33554432")
        run(flags+[str(Path(__file__).with_name("recovery_far.cpp")),"-o",str(exe)],check=True)
        res=run([str(exe)],text=True,capture_output=True,check=True)
        a,b,c,t,d,n,e,u,f,h=res.stdout.split()
        assert (a,b,c,d,e,f)==("PASS","far","calls","leaves","nodes","worst")
        assert int(t)==2*int(n)-1 and int(n)>0 and int(u)>0 and float(h)>0
        print(res.stdout.strip())
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main()
