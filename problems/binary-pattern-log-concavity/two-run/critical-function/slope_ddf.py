"""Distinct degrees of a slope resultant by exact interval products over F_p.
Compile with AVX2 and OpenMP. Python 3.11+, python-flint. Uses a private temp dir.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,Popen,PIPE
from array import array
import sys,os
from time import monotonic
from math import isqrt
from flint import nmod_poly as poly
import slope_fields as sf

def vector(f,l):
    a=list(map(int,f));assert len(a)<=l
    return a+[0]*(l-len(a))
def make_input(tmp,f,N):
    n=f.degree()
    p=f.modulus()
    x=poly([0,1],p);m=N//2
    assert f[0] and n<m and (p-1)%N==0
    f=f*pow(int(f.leading_coefficient()),-1,p)
    r=next(pow(a,(p-1)//N,p) for a in range(2,200) if pow(a,(p-1)//2,p)==p-1)
    assert pow(r,N//2,p)==p-1
    neg=-f.inverse_series_trunc(m)
    assert (f*neg).truncate(m)==poly([p-1],p)
    h=x**m%f
    t=array('I',[n,r]+vector(f,n+1)+vector(neg,m)+vector(h,n)+vector(x*h%f,n))
    assert t.itemsize==4
    (tmp/'ddf-input.bin').write_bytes(t.tobytes())
def compile_at(p,logN,d):
    f=Path(__file__).with_name("slope_ddf.cpp")
    dst=d/("block.exe" if os.name=="nt" else "block")
    run(["g++","-std=c++17","-march=native","-O3","-fopenmp","-DPRIME="+str(p),
         "-DLOGN="+str(logN),str(f),"-o",str(dst)],check=True)
    return dst

def coarse(f,jobs,A=768,L=1024,logN=18,small=False):
    n=f.degree();p=f.modulus()
    assert f.gcd(f.derivative()).degree()==0
    result=[]
    x=poly([0,1],p)
    with TemporaryDirectory() as d:
        tmp=Path(d)
        exe=compile_at(p,logN,tmp)
        make_input(tmp,f,1<<logN)
        def read(name):return poly(list(array('I',(tmp/name).read_bytes())),p)
        rest=f
        h=x
        upto=(n//2+A-1)//A
        detail=min(A,12)
        ok=False
        with Popen([str(exe),*map(str,(jobs,A,L,upto,detail))],cwd=tmp,stdout=PIPE,text=True) as proc:
            try:
                for line in proc.stdout:
                    code,q,*_,elapsed=line.split()
                    j=int(q)
                    if code!="GROUP":
                        print(line.strip(),flush=True);continue
                    if ok:continue
                    if small:
                        u=h
                        for _ in range(A):u=u.pow_mod(p,f)
                        assert read("giant%d.bin"%j)==u,(j,"giant")
                        h=u
                    elif j==1:
                        assert read("baby1.bin")==x.pow_mod(p,f,f.reverse().inverse_series_trunc(n+1))
                    a=(j-1)*A+1;b=j*A
                    prod=read("group%d.bin"%j)
                    g=prod.gcd(rest);d0=g.degree()
                    if d0:
                        rest=rest//g
                        degrees=[]
                        def separate(g,a,b):
                            deg=g.degree()
                            assert deg>=a
                            if deg<2*a:
                                assert deg<=b
                                return [deg]
                            if a==b:
                                assert not deg%a
                                return [a]*(deg//a)
                            parts=g.factor()[1]
                            assert all(a<=h.degree()<=b and t==1 for h,t in parts)
                            return [h.degree() for h,t in parts]
                        if d0<2*a:
                            degrees=separate(g,a,b)
                        else:
                            for z in range(detail):
                                if g.degree()==0:break
                                u=a+A*z//detail;v=a+A*(z+1)//detail-1
                                part=read("part%d-%d.bin"%(j,z)).gcd(g)
                                if part.degree():
                                    degrees.extend(separate(part,u,v))
                                    g=g//part
                            assert g.degree()==0
                        assert sum(degrees)==d0
                        result+=degrees
                        print("DDF",a,b,sorted(degrees),"left",rest.degree(),elapsed,flush=True)
                    elif j==1 or j%10==0:
                        print("DDF",a,b,"none","left",rest.degree(),elapsed,flush=True)
                    assert rest.degree()+sum(result)==n
                    if rest.degree()<2*(b+1):
                        if rest.degree():
                            assert rest.degree()>b
                            result.append(rest.degree())
                        ok=True
                        (tmp/"finished").touch()
            finally:
                (tmp/"finished").touch()
        assert ok and proc.returncode==0 and sum(result)==n
    return sorted(result)
def smoke(p=786433):
    import random
    r=random.Random(123454878)
    f=poly([r.randrange(p) for _ in range(952)],p)
    assert f.degree()==951
    expected=sorted(h.degree() for h,t in f.factor()[1])
    print("smoke factors",expected,flush=True)
    assert coarse(f,3,A=18,L=93,logN=11,small=True)==expected
    print("PASS reference DDF, direct Frobenius powers and modular composition",p,flush=True)
def run_one(p,k,jobs,cache=False,A=768,L=1024):
    t=monotonic()
    if cache:
        g=sf.load(p,k,"exploration/projection-%d-%d.bin"%(p,k))
    else:
        with TemporaryDirectory() as tmp:
            exe=sf.compile_at(p,tmp)
            g=sf.projection(p,k,Path(tmp)/"full.bin",exe,jobs)
    ans=coarse(g,jobs,A,L)
    print("DEGREES",k,p,*ans,flush=True)
    print("PASS projection",k,p,"time",round(monotonic()-t,2),flush=True)
    return ans
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    if len(sys.argv)==1:smoke()
    else:run_one(*map(int,sys.argv[1:]))
