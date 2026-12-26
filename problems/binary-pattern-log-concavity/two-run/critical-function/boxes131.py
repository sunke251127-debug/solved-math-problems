"""Frequency grouping of the factors of H_i for p=4 and 0<=z<=131."""
from smooth131 import CAP,configure,reg,derivative
from regular import poly,add,tensor
from functools import lru_cache
from math import ceil
from fractions import Fraction as F

def cap(j,n):
    a=F(11*j,7*(n+1))
    return ceil(CAP*(a-a**3/6+a**5/120)**2)
def set_free(z):
    @lru_cache(None)
    def blockfree(p,m,l):
        if m==0:return [1]
        return poly(blockfree(p,m-1,l-int(l>0)),reg.atom(p,4*z if l else 0))
    reg.block=blockfree

def original_marked(p,odd):
    U=[0]+[1]*p
    a=U if odd else [1]
    out=[poly(a,poly(reg.atom(p,i),add(reg.atom(p,j),U)))
         for i in [0,4*CAP] for j in [0,4*CAP]]
    if odd:
        out.extend(poly(add(U,[1]),poly(reg.atom(p,i),reg.atom(p,j)))
                   for i,j in [(0,0),(0,4*CAP),(4*CAP,4*CAP)])
    return out
plain=[(1,1),(2,2),(5,8),(10,18),(20,38),(25,47),(30,56),(42,80),(49,95)]
marks=[(18,23),(24,40)]
def cover(h,special):
 @lru_cache(None)
 def rec(u,mark):
  if u==h:return () if not mark else None
  choices=[]
  for is_mark in (0,1):
   if is_mark and not mark: continue
   flag=mark-is_mark
   for b,z in (marks if is_mark else plain):
    if u+b>h or cap(u+b+2*flag,72+h)>z:continue
    ans=rec(u+b,flag)
    if ans is not None:choices.append(((-b if is_mark else b),)+ans)
  return min(choices,key=lambda v:(len(v),v)) if choices else None
 return rec(0,special)

def main():
    if not __debug__:raise SystemExit('use assertions')
    configure()
    for l in (0,1):derivative(4,1,l,1,1)
    reg.marked=original_marked
    for kind in [0,1]:
        for h in range(24*kind,72+24*kind):
            assert cover(h,kind) is not None,('uncovered',h,kind)
    print("PASS all 144 residue classes",flush=True)
    for m,z in plain+[(72,131)]:
        set_free(z)
        print('plain',m,z,tensor(4,m,0,False,1,1),flush=True)
    for m,z in marks:
        set_free(z)
        for odd in (0,1):
            print('marked',m,z,odd,tensor(4,m,odd,True,1,1),flush=True)
if __name__=='__main__':main()
