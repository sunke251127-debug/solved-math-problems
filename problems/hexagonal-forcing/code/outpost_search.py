"""Search for small witnesses of the four-port exclusion (note 91).

This only discovers compact covers. The published covers are also
checked directly below, without depending on the search order or on
its heuristics. Lean checks them again against the geometric models.
Run with --search to repeat the greedy reduction.
"""
import sys
import re,ast
from pathlib import Path
from itertools import product,combinations
from trees import Site,closed,transform,O
def parsed(key):
    return next(p for p in [Path("formal",key+".lean"),Path("formal/twelve",key+".lean")] if p.is_file()).read_text("utf8")

def catalog(name):
    text=parsed(name).split('⟩]')[0]+'⟩'
    for line in re.findall(r'⟨(\[.*?)⟩',text):
        B,*U=ast.literal_eval(line)
        yield frozenset(B),list(map(lambda a:Site(*a),U))

def step(X,s):return transform(X,O,0,s.p,s.i)

roots=[frozenset(ast.literal_eval(s)) for s in re.findall(r'def cells4x\d .*? := (\[.*?\])',parsed('Grid4'))]
def ears(B):
    L=[]
    for p in B:
        for d in range(6):
            s=Site(p,d)
            G=s.cap()
            if G<=B and not closed(G)&(B-G-{p}):L.append(s)
    return sorted(L,key=lambda t:(t.p,t.i))
mini=[frozenset(ast.literal_eval(S)) for S in re.findall(r'def cap[01] .*? := (\[[^\]]*?\])',parsed('OutpostTiles'))]
def stamps(name):
    rows=[]
    for T,S in catalog(name):
        for plugs in product(mini,repeat=len(S)):
            tops=[step(Y,s) for Y,s in zip(plugs,S)]
            if any((X-{s.p})&closed(T) for X,s in zip(tops,S)):continue
            if any(closed(X)&Y for X,Y in combinations(tops,2)):continue
            V=(T-Site(O,0).cap()).union(*tops)
            rows.append(V)
    return rows

from functools import lru_cache
import random
def code(x):
    i,j=x;assert -16<=i<16 and -16<=j<16
    return 1<<((i+16)*32+j+16)
def bitmap(Q):return sum(map(code,Q))
def coat(m):
    return m|(m<<32)|(m<<31)|(m>>32)|(m>>31)|(m<<1)|(m>>1)
seats=[[(s,bitmap(closed(B-s.cap()))) for s in ears(B)] for B in roots]
@lru_cache(100000)
def mark(X,s):return bitmap(step(X,s))
def test(P,Q):
    for L in seats:
        trim=lambda x,t:[m for G in x if not ((m:=mark(G,t[0]))&t[1])]
        M=[trim(P,t) for t in L]
        if sum(map(bool,M))<2:continue
        N=[trim(Q,t) for t in L]
        for i,j in combinations(range(4),2):
            k,l=sorted({0,1,2,3}-{i,j})
            for x in M[i]:
                b=coat(x)
                for y in M[j]:
                    if b&y:continue
                    d=b|coat(y)
                    for v in N[k]:
                        if d&v:continue
                        f=d|coat(v)
                        if any(not f&w for w in N[l]):return False
    return True

def sieve(seed=0):
    rng=random.Random(seed)
    def clean(L):
        return sorted([X for X in set(L) if not any(Y<X for Y in L)],key=lambda x:(len(x),sorted(x)))
    P,Q=[clean(stamps(k)) for k in ('TrineStock','BridgeTable')]
    assert test(P,Q)
    def merge(J):
        while True:
            opts=list(combinations(range(len(J)),2))
            rng.shuffle(opts)
            opts.sort(key=lambda p:len(J[p[0]]^J[p[1]])+rng.random()*4)
            for i,j in opts:
                L=J[:]
                L[i]&=L.pop(j)
                if L[i] and (test(L,Q) if J is P else test(P,L)):
                    J[:]=clean(L)
                    break
            else:break
    merge(P);merge(Q)
    for J in [Q,P,Q,P]:
        I=list(range(len(J)))
        rng.shuffle(I)
        for i in I:
            B=sorted(J[i]);rng.shuffle(B)
            for p in B:
                a=J[i]
                J[i]-={p}
                if not J[i] or not test(P,Q):J[i]=a
        J[:]=clean(J)
        merge(J)
    assert test(P,Q)
    return (len(P)+len(Q),sum(map(len,P+Q)),[list(map(sorted,M)) for M in (P,Q)])

def cover(key):
    text=parsed("OutpostMasks").split("def "+key+" : Stock := ")[1].split("\n\n")[0].split("\ndef")[0]
    return [frozenset(X) for X in ast.literal_eval(text)]

def main():
    assert len(roots)==6 and len(mini)==2 and all(len(L)==4 for L in seats)
    P,Q=map(cover,["threes","twins"])
    assert test(P,Q)
    for key,expected,M in [("TrineStock",22,P),("BridgeTable",10,Q)]:
        A=stamps(key)
        assert len(list(catalog(key)))==expected
        assert all(any(G<=X for G in M) for X in A)
        print(key,expected,"layouts,",len(A),"surviving orientations,",len(M),"witnesses")
    if '--search' in sys.argv:
        n,m,L=sieve(8)
        print("Search result",n,m,L)
        for U,W in zip(L,(P,Q)):
            assert set(map(frozenset,U))==set(W)

if __name__=="__main__":
    main()
