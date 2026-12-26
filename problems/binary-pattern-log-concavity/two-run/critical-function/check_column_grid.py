"""Both ranges of p for 11 <= k <= 47. Compile each C++ source in a new temp directory."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,tempfile,subprocess
def check(name,jobs):
    grid=name=="column_grid"
    src=Path(__file__).resolve().with_name(name+".cpp")
    lo,hi=(11,47) if grid else (24,319)
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/(name+".exe" if os.name=="nt" else name)
        cmd=["g++","-std=c++17","-O3","-ffp-contract=off","-fno-fast-math"]
        if os.name=="nt":cmd+=["-Wl,--stack,67108864"]
        subprocess.run(cmd+[str(src),"-o",str(exe)],check=True)
        def run(i):
            p=subprocess.run([str(exe),str(i),str(i)],text=True,capture_output=True)
            if p.returncode:
                print(i,p.stdout,p.stderr,flush=True)
                p.check_returncode()
            line=p.stdout.strip()
            w=line.split()
            assert w[0]==("k" if grid else "p") and int(w[1])==i
            assert w[-2]==("leaves" if grid else "centers") and int(w[-1])>0
            if not grid:
                expected=sum(i*(5*(k+(t==1))+8)//2+2-(2*k+(t==1)+(t==4)-(t<=2)+3)
                        for k in range(11,48) for t in range(1,5))
                assert expected==int(w[-1])
            return line,int(w[-1])
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            total=0
            for line,value in pool.map(run,range(hi,lo-1,-1)):
                print(line,flush=True);total+=value
            print('PASS',name,lo,hi,'total',total,flush=True)
if __name__=="__main__":
    for name in ["column_grid","column_direct"]:check(name,int(sys.argv[1]) if len(sys.argv)>1 else 3)
