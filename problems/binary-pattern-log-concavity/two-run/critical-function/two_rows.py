"""Bounds for the remaining small rows. No decisions from floating-point estimates."""
from math import atanh, tanh, sqrt, floor
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import sys

from grid_checks import compiled, evaluate

MAX_K = 191

def d_sign(p, j, v, half=False):
    # a_i = 1000^i C_i(p,v/10^6), b_i = v a_i'.
    w = 1000*p
    a, b, c, d = 1, 0, w, 0
    for _ in range(j-1):
        a,b,c,d = c,d,w*c+v*a,w*d+v*(a+b)
    e,f = w*c+v*a,w*d+v*(a+b)
    m = j+1
    if half:
        assert m**3*v**j>c*c
    return ((p+2)*c+2*m*d)*a*e-c*(j*b*e+(j+2)*a*f)

def bracket(p,j):
    if j<=p:
        return 0
    m=j+1
    def estimate(z):
        x=1/sqrt(1+4*z/p**2)
        T=tanh(m*atanh(x))
        q=1/T
        return p+1+x*q-(q*q-1)/(q*q-x*x)*x*q*(m*m+1-2*m*x*T)
    lo=hi=p*p
    while estimate(hi)>0:
        hi*=2
    for _ in range(55):
        mid=(lo+hi)/2
        if estimate(mid)>0:
            lo=mid
        else:
            hi=mid
    v=floor(hi*10**6)
    while d_sign(p,j,v-1)<0:
        v-=1
    while d_sign(p,j,v)>0:
        v+=1
    assert 0<v<2**60 and d_sign(p,j,v-1)>=0>=d_sign(p,j,v)
    if p==2 and j>=59:
        d_sign(p,j,v//2,True)
    return v

def make(file):
    with file.open("w",encoding="ascii") as stream:
        for p in range(2,55):
            old={}
            for j in range(1,MAX_K+1,2):
                v=bracket(p,j)
                h=max((a for a,w in old.items() if not w or w>=v-1),default=0) if v else 0
                if p<=7 and j>=17:
                    assert not h or h<17
                print(p,j,v,h,file=stream)
                old[j]=v
    print("PASS first-order brackets and half-interval tests",flush=True)

def main(jobs):
    assert 1<=jobs<=8 and MAX_K==191
    with TemporaryDirectory() as directory,compiled("two_rows.cpp") as exe:
        file=Path(directory)/"caps.dat"
        make(file)
        def one(p):
            lo=22 if p==2 else 16
            line=evaluate(exe,p,lo,MAX_K,file).strip()
            assert line.startswith(f"PASS p {p} k {lo}..{MAX_K} finite ")
            return line
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for row in pool.map(one,range(2,55)):
                print(row,flush=True)
    print("PASS 53 modes through k=191")


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 2)
