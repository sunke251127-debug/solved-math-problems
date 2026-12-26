"""Construct and certify the two four-variable polynomials of 16-model.md."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from fractions import Fraction as F
from pathlib import Path
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory
import sys

from grid_checks import compiled, evaluate
from axis_curve import verify_curves


def polynomial(stream, shape, radius_limits, moment_limits, size):
    H,T,Q,E=shape
    columns=[[0]*s for s in shape]
    distance=0
    for h in range(H):
        for t in range(T):
            data=stream.read(32*E*Q)
            assert len(data)==32*E*Q
            zero=[[0,0,0] for _ in range(E)]
            for i,(a,b,c,d) in enumerate(iter_unpack("=4q",data)):
                x=max(abs(a),abs(b),abs(c),abs(d))
                if x:
                    q,e=divmod(i,E)
                    sign=1-2*(q%2)
                    for n,v in enumerate((b,c,d)):
                        zero[e][n]+=sign*(v-a)
                    columns[0][h]+=x
                    columns[1][t]+=x
                    columns[2][q]+=x
                    columns[3][e]+=x
            distance+=sum(max(map(abs,row)) for row in zero)
    den=1<<60
    if H==10:
        assert distance<F("1e-12")*den
    assert sum(columns[0])<F(size)*den
    for r,terms,w,m in zip(("6","1.62","1.1236","2.05"),columns,
                            radius_limits,moment_limits,strict=True):
        assert sum(i*i*x for i,x in enumerate(terms))<F(m)*den
        assert sum(F(r)**i*x for i,x in enumerate(terms))<F(w)*den


def check_model(file):
    with file.open("rb") as stream:
        polynomial(stream,(10,26,212,64),(4,3,2,5000000),(".28",".53",".45","1.35"),"1.8")
        polynomial(stream,(5,7,48,18),(1,1,1,"1.3"),(".011",".13",".007",".27"),".67")
        assert not stream.read(1)


@contextmanager
def make_model():
    with TemporaryDirectory() as directory:
        file=Path(directory)/"polynomials.bin"
        with compiled("two_saddle_fit.cpp") as exe:
            run([str(exe),str(file)],check=True,capture_output=True)
        check_model(file)
        yield file


def panel(row,i):
    f=row.split()
    assert f[:2]==["Panel",str(i)]
    assert f[2:6:2]==["G","I"] and f[6]=="span" and f[9]=="max" and f[11]=="where"
    assert len(f)==16
    assert 0<=F(f[3])<F("9e-16") and 0<=F(f[5])<F("1.95e-6")
    assert F(".3065")<F(f[7])<F(f[8])<F(".659")
    assert 0<F(f[10])<F("1.79")
    return "PASS panel %d absolute residuals < 1e-15 2e-6"%(i,)


def main(jobs):
    assert 1<=jobs<=5
    with compiled("two_saddle_domain.cpp") as exe:
        rows=evaluate(exe).strip().splitlines()
        assert len(rows)==7 and all(row.startswith("PASS ") for row in rows)
        for row in rows: print(row,flush=True)
    with make_model() as file,compiled("two_saddle_checkfit.cpp") as exe:
        def one(block):
            a,b=block
            rows=evaluate(exe,file,a,b).strip().splitlines()
            return [panel(row,i) for row,i in zip(rows,range(a,b),strict=True)]
        print("PASS integer coefficient bounds",flush=True)
        blocks=[(30*i//jobs,30*(i+1)//jobs) for i in range(jobs)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for lines in pool.map(one,blocks):
                for row in lines: print(row,flush=True)
        print("PASS 30 x 108 x 460 x 115 nodes, all four directions",flush=True)
        verify_curves(file)


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
