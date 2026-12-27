"""Certificate generator for five- and six-port leaf regions.

Recorded bodies omit the visible pair of their shared terminal.
Every coordinate and every rejection is verified in Lean, including both
orders of the two rays at the shared contact.
"""
from lean_five import (FOLDER, SAVED, file_start, end_file, points, arr, step,
                       canon, pose, precompute, ring, seat, real_cells)
from lean_shapes import near, hall_sets, coord
from lattice import valid, adjacency, perfect, Poset, black, walk
from lean_pins import witness,bits
from splice import transform, O
from state import states
from collections import Counter
from itertools import combinations
import argparse

def models(B,U):
    return list(B)+[v for p,d in U for v in (p,step(p,d),step(p,d+1))]

def short_cores():
    return [canon(b) for b in (((0,0),(1,0),(2,0)),((0,0),(1,0),(1,1)),((0,0),(1,0),(0,1)))]

def positions(B):
    w=set(B).union(*map(near,B))
    return [(p,j) for p in sorted(w-set(B)) for j in range(6)
            if step(p,j) not in w and step(p,j+1) not in w]

def compatible(u,v):
    p,i=u
    q,j=v
    if p==q:
        return False
    C={step(p,i),step(p,i+1)}
    D={step(q,j),step(q,j+1)}
    return not D.intersection(C.union(*map(near,C))) and not (near(p)&D or near(q)&C)

def cases(k):
    if k==6:
        for B in precompute(4)[4]:
            for i in (0,2,1):
                yield B,ring(B)[i::3]
    elif k==5:
        for B in short_cores():
            for U in combinations(positions(B),5):
                if all(compatible(u,v) for u,v in combinations(U,2)):
                    yield B,list(U)

def local(P,U,j):
    p,d=U[j]
    cap=[step(p,d),step(p,d+1)]
    terminals={P.block[v] for x in cap for v in walk(x)}
    assert len(terminals)==1
    t=next(iter(terminals))
    assert P.inter[t]==set(cap)
    assert (t in P.sources)==bool(d%2)
    budget=[sum(i!=j and (z%2)==c for i,(_,z) in enumerate(U)) for c in (0,1)]
    for X,M in states(P):
        sign=X>>t&1
        R=list(bits(M&~(1<<t)))
        if len(R)<budget[sign]:
            return 'root',X,[t]+R,sign
    return 'ok',[tuple(sorted(transform(P.S-set(cap),p,d,O,0,f))) for f in (False,True)]

def plans(k):
    hist=Counter()
    reps=set()
    ids=[]
    for B,U in cases(k):
        seq=models(B,U)
        C=set(seq)
        assert len(seq)==len(C) and valid(C)
        g=adjacency(C)
        if 2*sum(map(black,g))!=len(g):
            hist['balance']+=1
            ids.append((B,U,'balance',None))
            continue
        if not perfect(g):
            hist['hall']+=1
            ids.append((B,U,'hall',hall_sets(g)))
            continue
        P=Poset(C)
        tags=[]
        for j in range(k):
            a=local(P,U,j)
            if a[0]=='ok':
                reps.update(a[1])
            hist[a[0]]+=1
            tags.append(a)
        ids.append((B,U,'leaf',tags))
    print('ports',k,len(ids),hist,'oriented',len(reps))
    assert len(reps)==10
    return sorted(reps),ids

def rooted(k,i,j,T,D,label,cap):
    _,one,roots,c=D
    n=f'Anchor{k}_{i}_{j}'
    s=witness(n,T,None,(one,roots))
    sign='true' if c else 'false'
    return n,s+f"""
theorem fact : Anchored ({label}).toFinset (verts ({cap} : List Pt).toFinset) {sign} {len(roots)-1} := by
  apply net.anchored pins
  · unfold Layout.lists
    decide +kernel
  · unfold Mesh.Verified
    decide +kernel
  · unfold Mesh.Monotone
    decide +kernel
  · unfold Mesh.Follows
    decide +kernel
  · unfold Mesh.Rooted
    decide +kernel
end {n}
"""

def test(k,i,record,reps):
    B,U,tag,info=record
    ul=arr(map(seat,U))
    label=f'Seat.model {points(B)} {ul}'
    pre=[]
    result=[f'theorem leaf{k}_{i} : LeafTest branch{k} {points(B)} {ul} := by']
    if tag=='balance':
        result+=['  exact fun m => (no_balance (by decide +kernel) m).elim']
    elif tag=='hall':
        X,Y=info
        result+=[f'  exact fun m => (hall_bad (X:={points(X)}) (Y:={points(Y)}) (by decide +kernel) m).elim']
    else:
        result+=['  intro _ s hs','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs',
                 '  rcases hs with '+'|'.join(['rfl']*k)]
        for j,a in enumerate(info):
            p,d=U[j]
            cap=points([step(p,d),step(p,d+1)])
            seat_in=f'(s:={seat(U[j])})'
            if a[0]=='ok':
                x,y=[reps.index(R) for R in a[1]]
                g=pose((p,d,False))
                q=pose((p,d,True))
                result+=[f'  · exact fun _ => fits_two {seat_in} (i:={x}) (j:={y})',
                         f'      (L:=branch{k}row{x}) (K:=branch{k}row{y}) rfl rfl {g} {q}',
                         '      (by decide +kernel) (by decide +kernel)']
            else:
                n,form=rooted(k,i,j,models(B,U),a,label,cap)
                pre.append(form)
                result+=[f'  · exact bad_root {seat_in} {n}.fact (by decide +kernel)']
    return pre+['']+result+['']

def tables(k):
    reps,records=plans(k)
    a=file_start('LeafReal','LeafScreen')
    for i,R in enumerate(reps):
        a += [f'def branch{k}row{i} : List Pt := {points(R)}']
    a += ['',f'def branch{k} : Stock := '+arr(f'branch{k}row{i}' for i in range(len(reps))),'']
    end_file(f'Leaves{k}',a)
    every=3 if k==6 else 6
    names=[]
    for start in range(0,len(records),every):
        name=f'Leaves{k}Part{start//every}'
        a=file_start(f'Leaves{k}')+['open Hex.Table','attribute [local instance 2500] Hex.Table.bounded','']
        for i in range(start,min(start+every,len(records))):
            a+=test(k,i,records[i],reps)
        end_file(name,a)
        names.append(name)
    return names
def cover5(names):
    results=list(cases(5))
    files=[]
    for c,B in enumerate(short_cores()):
        ix=[i for i,(b,U) in enumerate(results) if b==B]
        f=f'FivePorts{c}'
        files.append(f)
        a=file_start('LeafCases',*names)
        L=arr(map(seat,positions(B)))
        U='[\n  '+',\n  '.join(arr(map(seat,results[i][1])) for i in ix)+']'
        a+=[f'def sites5_{c} : List Seat := {L}',f'def pieces5_{c} : List (List Seat) := {U}','',
            f'theorem tree5_{c} : Test5 branch5 (triple {c}) := by',
            f'  refine ⟨sites5_{c},pieces5_{c},by decide +kernel,by decide +kernel,?_⟩',
            '  intro U m',f'  simp only [pieces5_{c},List.mem_cons,List.not_mem_nil,or_false] at m',
            '  rcases m with '+'|'.join(['rfl']*len(ix))]
        a += [f'  · exact leaf5_{i}' for i in ix]+['']
        end_file(f,a)
    return files

def combine_leaves(short,six):
    a=file_start(*(short+six))
    a+=['theorem all5tests (v : Fin 3) : Test5 branch5 (triple v) := by',
        '  rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 by decide) v with rfl|rfl|rfl',
        '  · exact tree5_0','  · exact tree5_1','  exact tree5_2','',
        'theorem all6tests (B) (m : B ∈ pool4) : Test6 branch6 B := by',
        '  simp only [pool4,List.mem_cons,List.not_mem_nil,or_false] at m',
        '  rcases m with rfl|rfl|rfl|rfl']
    for i in range(4):
        a+=[f'  · exact ⟨_,_,_,checked6_{i},leaf6_{3*i},leaf6_{3*i+1},leaf6_{3*i+2}⟩']
    a+=['','variable (D : World) {k : ℕ} {i : D.Area} {t : D.Gate}','']
    for k,name in [(5,'five_leaf'),(6,'six_leaf')]:
        label='five' if k==5 else 'six'
        a+=[f'theorem {name} (hk : 3 ≤ k) (a : Optimal D.A k) (w : D.joint i={{t}})',
            f'    (q : (D.figures i).q={k}) : D.BranchList i t branch{k} :=',
            f'  D.leaf_{label} hk a w q all{k}tests','']
    end_file('LeafCoverage',a)

def run():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    combine_leaves(cover5(tables(5)),tables(6))
    for nm,s in SAVED.items():
        f=FOLDER/(nm+'.lean')
        if args.write:
            f.write_text(s,encoding='utf-8',newline='\n')
        if f.read_text(encoding='utf-8')!=s:
            raise RuntimeError(f)
    print(len(SAVED),'leaf modules reproduced.')

if __name__=='__main__':
    run()
