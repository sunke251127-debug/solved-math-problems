"""Check deg_Q(length ratio)>2 at the eventual envelope contact."""
from pathlib import Path
import sys,subprocess,tempfile
from math import isqrt
import edge_modular as e

def data(p):
    assert 233<=p<=1021 and all(p%i for i in range(2,isqrt(p)+1))
    e.P=p
    e.setup()
    assert all(len(t)==25 and all(a[-1] for a in t) for t in e.rows)
    assert e.special()==[0]*8
    d=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    vals=[d]
    for k,t in enumerate(e.rows):
        for j,a in enumerate(t):
            assert len(a)==228+2*k-2*j
            vals+=a
    for a in [e.A,e.R,e.S]:
        vals+=[len(a),*a]
    return ' '.join(map(str,vals))+'\n'

def check(p):
    s=data(p)
    src=Path(__file__).resolve().with_suffix('.cpp')
    with tempfile.TemporaryDirectory() as d:
        out=Path(d)/'extension.exe'
        subprocess.run(['g++','-std=c++17','-O3','-march=native','-DPRIME='+str(p),
                        str(src),'-o',str(out)],check=True)
        r=subprocess.run([str(out)],input=s,text=True,capture_output=True)
        print(r.stdout.strip(),flush=True)
        if r.returncode:
            print(r.stderr,flush=True)
            return False
        assert 'elements '+str(p*p)+' ' in r.stdout
        return r.stdout.endswith('PASS all quadratic length residues\n')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    assert check(int(sys.argv[1]) if len(sys.argv)>1 else 509)
