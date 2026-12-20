"""Partition the parameter rectangle; every process checks its own whole interval."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys,tempfile
def check(jobs):
    src=Path(__file__).resolve().with_name("column_high.cpp")
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/("saddle.exe" if os.name=="nt" else "saddle")
        cmd=["g++","-std=c++17","-O3","-ffp-contract=off","-fno-fast-math"]
        if os.name=="nt":cmd+=["-Wl,--stack,67108864"]
        subprocess.run(cmd+[str(src),"-o",str(exe)],check=True)
        tasks=[]
        for t in (5,6,7,8,0,1,2,3,4,9,*range(10,49)):
            step=1 if t<10 else (4 if t<14 else 16)
            for i in range(16-step,-1,-step):tasks.append((t,i,i+step))
        assert sorted(16*t+k for t,i,j in tasks for k in range(i,j))==list(range(49*16))
        def run(work):
            t,i,j=work
            p=subprocess.run([str(exe),str(t),str(t),str(i),str(j)],text=True,capture_output=True)
            if p.returncode:
                print(work,p.stdout,p.stderr,flush=True)
                p.check_returncode()
            r=p.stdout.strip().split()
            assert r[:5]==['panel',str(t),'z',str(i),str(j)] and len(r)==11
            assert r[7]=='leaves' and int(r[8])>0 and float(r[10])>0
            print(p.stdout.strip(),flush=True)
            return int(r[8])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            print("PASS all",len(tasks),"tasks, terminal boxes",sum(pool.map(run,tasks)))
if __name__=="__main__":check(int(sys.argv[1]) if len(sys.argv)>1 else 3)
