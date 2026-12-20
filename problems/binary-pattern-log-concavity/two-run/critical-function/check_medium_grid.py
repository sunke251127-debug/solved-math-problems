"""Compile and run every finite lattice box in the middle region for 12<=k<=239, in all directions."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,tempfile,subprocess
def main(jobs=3):
    src=Path(__file__).resolve().with_name("medium_grid.cpp")
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/("grid.exe" if os.name=="nt" else "grid")
        cmd=["g++","-std=c++17","-O3","-ffp-contract=off","-fno-fast-math"]
        if os.name=="nt":cmd+=["-Wl,--stack,67108864"]
        subprocess.run(cmd+[str(src),"-o",str(exe)],check=True)
        def run(bounds):
            a,b=bounds
            p=subprocess.run([str(exe),str(a),str(b)],text=True,capture_output=True)
            if p.returncode:
                print(a,b,p.stdout,p.stderr,flush=True)
                p.check_returncode()
            data=[w.split() for w in p.stdout.splitlines()]
            assert [int(w[1]) for w in data]==list(range(a,b+1))
            assert all(w[0]=="k" and w[6]=="leaves" and int(w[7])>0 for w in data)
            print("checked",a,b,"boxes",sum(int(w[7]) for w in data),flush=True)
            return data
        blocks=[(i,min(i+1,239)) for i in range(12,240,2)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            rows=sum(pool.map(run,blocks[::-1]),[])
        rows.sort(key=lambda x:int(x[1]))
        assert [int(w[1]) for w in rows]==list(range(12,240))
        for w in rows:print(*w[:8])
        print("PASS 12..239 cells",sum(int(w[7]) for w in rows))
if __name__=="__main__":main(int(sys.argv[1]) if len(sys.argv)>1 else 3)
