"""Complete the contour bound for k>=240 outside 11.5<t<12.5."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from sys import argv
import os
def verify(jobs):
    with TemporaryDirectory() as d:
        exe=Path(d)/("far.exe" if os.name=="nt" else "far")
        flags=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":flags.append("-Wl,--stack,33554432")
        run(flags+[str(Path(__file__).with_name("effective_far.cpp")),"-o",str(exe)],check=True)
        def one(q):
            a,b=q
            r=run([str(exe),str(a),str(b)],capture_output=True,text=True)
            if r.returncode:
                print("unresolved",q,r.stdout,r.stderr,flush=True)
                r.check_returncode()
            row=r.stdout.split()
            assert row[:4]==["PASS",str(a),str(b),"leaves"] and int(row[4])>0 and float(row[-1])>0
            print(r.stdout.strip(),flush=True)
            return int(row[4])
        work=[(0,64),(14*64,48*64)]
        for a,b in ((64,736),(800,896)):
            work.extend((s,s+16) for s in range(a,b,16))
        assert sorted(t for a,b in work for t in range(a,b))==[*range(736),*range(800,48*64)]
        work.sort(key=lambda q:abs(q[0]-768))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS far panels",len(work),"leaves",sum(pool.map(one,work)))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    verify(int(argv[1]) if len(argv)>1 else 4)
