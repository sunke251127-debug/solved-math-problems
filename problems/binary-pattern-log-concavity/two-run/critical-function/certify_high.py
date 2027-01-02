"""Build and verify all the continuum saddle boxes, with separate worker logs."""
from pathlib import Path
import subprocess, tempfile, sys
from concurrent.futures import ThreadPoolExecutor
import os

def main():
    here=Path(__file__).resolve().parent
    panels=[(0,1),(2,3),(4,4),(5,5),(6,8),(9,31)]
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/("high.exe" if os.name=="nt" else "high")
        subprocess.run(["g++","-std=c++17","-O3","-fno-fast-math","-ffp-contract=off",
                        str(here/"continuum_high.cpp"),"-o",str(exe)],check=True)
        def worker(bounds):
            a,b=bounds
            result=subprocess.run([str(exe),"144","240",str(a),str(b)],text=True,capture_output=True)
            print(result.stdout,result.stderr,flush=True)
            result.check_returncode()
            lines=result.stdout.splitlines()
            pieces=[int(x.split()[1]) for x in lines if x.startswith("panel ")]
            assert pieces==list(range(a,b+1))
            assert lines[-1].startswith("checked %s..%s far "%(a,b))
            return pieces
        with ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 2) as pool:
            rows=list(pool.map(worker,panels))
        assert sum(rows,[])==list(range(32))
        print("PASS 32 full panels and t >= 32")
if __name__=="__main__":
    main()
