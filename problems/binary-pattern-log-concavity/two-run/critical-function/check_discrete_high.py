"""Run the finite-grid high-column interval certificate, with a complete tiling of the domain."""
import sys,subprocess,tempfile,os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

def verify(jobs=3):
    src=Path(__file__).resolve().with_name('discrete_high.cpp')
    with tempfile.TemporaryDirectory() as path:
        exe=Path(path)/("high.exe" if os.name=="nt" else "high")
        cmd=["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off"]
        if os.name=="nt":cmd+=["-Wl,--stack,33554432"]
        subprocess.run(cmd+[str(src),"-o",str(exe)],check=True)
        def run(a):
            t,h,i,j=a
            r=subprocess.run([str(exe),"72","108","2",*map(str,a)],capture_output=True,text=True)
            if r.returncode:
                print("UNRESOLVED",a,r.stdout,r.stderr,flush=True)
                r.check_returncode()
            d=r.stdout.splitlines()
            assert d[-1].startswith("checked %s..%s far "%(t,h))
            assert len(d)==h-t+2
            for m,line in enumerate(d[:-1]):
                assert line.startswith("panel %d [%d,%d] cumulative "%(m+t,i,j))
            leaves=int(d[-2].split()[-1]);assert leaves>0
            print("PASS",a,"boxes",leaves,flush=True)
            return leaves
        work=[]
        for i in range(14):
            if 4<=i<=9:
                work.extend((i,i,j,j+16) for j in range(0,64,16))
            elif i not in [11,12]:
                work.append((i,i,0,64))
        work.append((14,47,0,64))
        pts=[0,1,2,3,4,5,6,7,8,10,12,16,20,24,32,48,64]
        for i,j in zip(pts,pts[1:]):
            work.extend([(11,11,64-j,64-i),(12,12,i,j)])
        def tiles():
            for t,h,i,j in work:
                for l in range(t,h+1):
                    for m in range(i,j):yield 64*l+m
        assert sorted(tiles())==list(range(48*64))
        work.sort(key=lambda w:abs((w[0]+(w[2]+w[3])/128)-11.96))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS all panels; boxes",sum(pool.map(run,work)))
if __name__=="__main__":verify(int(sys.argv[1]) if len(sys.argv)>1 else 3)
