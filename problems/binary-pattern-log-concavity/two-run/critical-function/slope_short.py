"""Partial Frobenius test for remaining small degrees of a slope polynomial."""
from slope_ddf import *
def short(p,k,limit,jobs=1,cache=False):
    with TemporaryDirectory() as d:
        tmp=Path(d)
        if cache:g=sf.load(p,k,"exploration/projection-%d-%d.bin"%(p,k))
        else:
            exe=sf.compile_at(p,tmp)
            g=sf.projection(p,k,tmp/"full.bin",exe,jobs)
        return find_small(g,limit,jobs)

def find_small(g,limit,jobs):
    p=g.modulus()
    with TemporaryDirectory() as d:
        tmp=Path(d)
        exe=compile_at(p,18,tmp)
        assert g.gcd(g.derivative()).degree()==0
        make_input(tmp,g,1<<18)
        run([str(exe),str(jobs),str(limit),"16","1","0"],cwd=tmp,check=True)
        group=poly(list(array("I",(tmp/"group1.bin").read_bytes())),p)
        parts=g.gcd(group)
        s=sorted(q.degree() for q,h in parts.factor()[1])
        assert sum(s)==parts.degree() and all(x<=limit for x in s)
        print("SMALL",p,limit,*s,flush=True)
        return s
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    short(*map(int,sys.argv[1:]))
