"""Recompute the two large irreducibility certificates and the three joint signs.
Usage: python -B slope_degree.py 6. No input files beyond the source code.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from math import lcm,gcd,isqrt
from sys import argv
from time import monotonic
import slope_fields as sf
import slope_ddf as ddf
from slope_short import find_small
from slope_signs import parity,small
from flint import nmod_mat
N={114:117367,116:120893}
P=(786433,5767169,7340033,8650753,10223617,11272193)
# limit 0 = complete degree list. A positive limit asks for all degrees <= limit.
PLANS={
    114:[(0,0),(1,0),(2,0),(3,0),(5,14),(4,14)],
    116:[(0,0),(1,0),(2,0),(4,356),(3,74)]
}
EXPECTED={
    (114,0):[1,5,6,8,13,18,149,806,2595,5523,5785,16707,19795,65956],
    (114,1):[2,2,6,12,33,90,306,750,1046,1073,3050,3739,6384,39731,61143],
    (114,2):[1,1,2,9,14,129,210,236,328,426,11859,23386,39169,41597],
    (114,3):[1,2,9,10,12,14,26,33,240,1586,14943,100491],
    (114,4):[1,8,14],
    (114,5):[2,9],
    (116,0):[2,14,14,29,29,54,228,1654,2807,18451,44080,53531],
    (116,1):[1,1,1,1,2,2,13,16,26,59,120,125,266,4781,16844,24742,73893],
    (116,2):[1,3,3,73,167,185,356,657,755,853,1167,116673],
    (116,3):[1,1,12],
    (116,4):[1,2,16,27,55],
}
def prime(p):
    return p>1 and all(p%j for j in range(2,isqrt(p)+1))
def group_check(k,d):
    n=N[k]
    c1,c2,z,q=(241,487,149,1499) if k==114 else (53,2281,59,4211)
    assert n==c1*c2 and all(map(prime,(c1,c2,z,q)))
    assert q>max(c1,c2) and any(t%q==0 for t in d)
    assert z<=n-3 and d.count(z)==1 and gcd(z,lcm(*(t for t in d if t!=z)))==1
    print("Jordan witnesses",k,"cycle",z,"prime order divisor",q,flush=True)
def run(jobs):
    assert jobs>=1
    start=monotonic()
    signs={}
    for k in (114,116):
        n=N[k]
        possible=(1<<(n//2+1))-2
        for i,limit in PLANS[k]:
            p=P[i]
            with TemporaryDirectory() as tmp:
                exe=sf.compile_at(p,tmp)
                g=sf.projection(p,k,Path(tmp)/"projection.bin",exe,jobs)
            assert g.degree()==n
            odd=parity(g)
            signs[k,i]=odd
            if limit<0:continue
            if limit:
                degrees=find_small(g,limit,jobs)
            else:
                degrees=ddf.coarse(g,jobs,A=576,L=1024)
                assert sum(degrees)==n and odd==(n-len(degrees))%2
                if (k,i) in [(114,0),(116,1)]:group_check(k,degrees)
            assert degrees==EXPECTED[k,i]
            s=1
            for d in degrees:s|=s<<d
            if limit:s|=(-1)<<(limit+1)
            possible&=s
            print("FACTORS",k,p,limit,*degrees,flush=True)
            print("candidate counts",possible.bit_count(),"max",max(0,possible.bit_length()-1),
                  "elapsed",round(monotonic()-start,1),flush=True)
        assert not possible and signs[k,0]==1
        print("PASS irreducible and symmetric",k,n,flush=True)
    rows=[]
    for i in (0,3,4):
        rows.append([small(P[i]),signs[114,i],signs[116,i]])
        print("DISCR",P[i],*rows[-1],flush=True)
    assert nmod_mat(rows,2).rank()==3
    print("PASS independent discriminant square classes")
if __name__=="__main__":
    if not __debug__:raise SystemExit("assertions are required")
    run(int(argv[1]) if len(argv)>1 else 4)
