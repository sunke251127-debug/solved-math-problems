"""Discriminant square classes of the three slope fields via good primes."""
from flint import nmod_poly as poly
import slope_fields as f
from column_value import slope_poly
def parity(g):
    p=g.modulus()
    d=pow(int(g.discriminant()),(p-1)//2,p)
    assert d in (1,p-1)
    return int(d==p-1)
def small(p):
    h=poly([x%p for x in slope_poly()],p)
    assert h.degree()==100
    return parity(h)
if __name__=="__main__":
    for p in [786433,5767169,7340033,8650753]:
        v=[small(p)]
        for k in [114,116]:
            a=f.load(p,k,"exploration/projection-%d-%d.bin"%(p,k))
            v.append(parity(a))
        print("DISCR",p,*v,flush=True)
