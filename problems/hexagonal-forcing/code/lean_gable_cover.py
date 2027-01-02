"""All choices of a 6-cell terminal, its reference direction, and a compatible small centre.

Tripods are normalized at the positive region. In rows 13 and 29 the 22-unit
branch is not positive. A second frame in those two rows puts its contact at
the origin. Lean checks both frames, including the two socket orientations.
"""
from lean_gable_price import (TYPES, COMMON, classify, shell, rhs, name, arm_name,
                              menu, start, save, check, seat, points, arr, layout)
from gable_counts import frames, core_list, usable, posed, prows, O, closed
from lean_capes import pose, port, bump, turn


def emit(n,out):
    save('lean_gable_cover',n,out)


def centre(m):
    return f'gableCore{m}'


def core(m,i):
    return centre(m)+f'x{i}'


def core_set(m):
    return f'GableSeed{m}'


def stock(m):
    C=core_list(m)
    out=start('GableMap')
    out.remove('open Charge Saddle Saddle.Gauge Shores')
    out += [f'def {core(m,i)} : List Pt := {points(X)}' for i,X in enumerate(C)]
    out += [f'def {centre(m)} : Stock := '+arr(core(m,i) for i in range(len(C)))]
    emit(core_set(m),out)


def triple(U,K):
    return f'⟨{points(sorted(U))},{seat(K[0])},{seat(K[1])}⟩'


def tripod(j):
    U,K=list(prows())[j//2]
    if j%2:
        K=K[::-1]
    return triple(U,[(x.p,x.i) for x in K]),K[1]


def names(t,j):
    return f'GablePass{t}r{j}'


def proof(t,j,r):
    M=COMMON[t]
    D,K,U=shell(t,j,r)
    A=set(core_list(M)[r])
    front={(1,0),(0,1)}
    body='point'+str(r)
    out=[f'theorem {body} (u : Disjoint {core(M,r)}.toFinset hub.room.toFinset)',
         f'    (e : Apart {core(M,r)}.toFinset (hub.room.toFinset \\ basePair.toFinset)) :',
         f'    Grow.Gable.Pointing GableAtlas{t}.stock {name(t)} hub {core(M,r)} := by']
    if A&set(U):
        out[1]=out[1].replace('(e :','(_e :')
        return out+[f'  have v : ¬Disjoint {core(M,r)}.toFinset hub.room.toFinset := by decide +kernel',
                    '  exact (v u).elim','']
    if closed(set(U)-front)&A:
        out[0]=out[0].replace('(u :','(_u :')
        return out+[f'  have v : ¬Apart {core(M,r)}.toFinset (hub.room.toFinset \\ basePair.toFinset) := by',
                    '    unfold Apart','    decide +kernel','  exact (v e).elim','']
    out[0]=out[0].replace('(u :','(_u :')
    out[1]=out[1].replace('(e :','(_e :')
    assert closed(U)&A=={O} and closed(A)&set(U)==front
    reps,used,*_=classify(t)
    if (j,r,0) in used:
        i=used[j,r,0][0]
        key,F,S,*_=reps[i]
        g,swapped=next(posed(F,S,key[-1],D,K,0,t))
        B=layout(t,i)
        w,e=('east','west') if swapped else ('west','east')
        entry=('Grow.Gable.reverse ' if swapped else '')+f'GableAtlas{t}.at{i}'
        return out+[f'  refine ⟨{B}.shape,{B}.{w},{B}.{e},{pose(g)},?_,?_,?_,{entry}⟩',
                    '  all_goals decide +kernel','']
    I,L=usable(t,j,r,0,0)
    J,R=usable(t,j,r,1,1)
    out += [f'  let base : List Pt := {points(D)}',f'  let s : Seat := {seat(K[0])}',
            f'  let t : Seat := {seat(K[1])}',
            '  refine ⟨base,s,t,Saddle.identity,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩']
    for l,Q,V,u,s in [(0,I,L,32,'s'),(1,J,R,t,'t')]:
        if Q and (not I or not J):
            continue
        A=[p for p in D if p not in port(*K[l])]
        B=[bump(A,turn(X,K[l])) for X in rhs(u)]
        assert set(Q)=={i for i,v in enumerate(B) if not v}
        panels=arr(f'⟨{points(v)},{i},0,0⟩' for i,v in enumerate(V))
        slots=arr(v or f'.save {Q.index(i)}' for i,v in enumerate(B))
        out += [f'  have take{l} : Accepts base {s} {name(u)} {panels} :=',
                f'    accepts_of {slots} (by decide +kernel)']
        if not Q:
            return out+[('  exact JoinsAt.vacantL take0' if l==0 else '  exact JoinsAt.vacantR take1'),'']
    assert all(not closed(X).isdisjoint(Y) for X in L for Y in R)
    return out+['  apply Grow.Gable.impossible take0 take1','  unfold Apart','  decide +kernel','']


def series(t,j):
    m=COMMON[t]
    R,K=frames(t)[j]
    H=triple(R,[(w.p,w.i) for w in K])
    U,f=tripod(j)
    nm=names(t,j)
    out=start('GableGap',f'GableAtlas{t}',core_set(m),menu(t))+[f'namespace {nm}',
        f'open GableAtlas{t}',f'def hub : Triple := {H}',f'def mark : Triple := {U}','']
    for r in range(len(core_list(m))):
        out.extend(proof(t,j,r))
    move=pose((f.p,f.i,False)) if m==22 else 'Saddle.identity'
    kind='There' if m==22 else 'Here'
    out += [f'theorem aim : Grow.Gable.{kind} GableAtlas{t}.stock {name(t)} {centre(m)} mark := by',
            f'  refine ⟨hub,{move},by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩',
            '  intro X h',f'  simp only [{centre(m)},List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in core_list(m))]
    out += [f'  · exact point{i}' for i in range(len(core_list(m)))]
    emit(nm,out+['',f'end {nm}'])


def points_all(t):
    m=COMMON[t]
    kind='There' if m==22 else 'Here'
    U=[names(t,j) for j in range(22)]
    nm=f'GableDoors{t}'
    out=start(*U)+[f'namespace {nm}',f'open GableAtlas{t}','',
            f'theorem turns : ∀ R ∈ tripods, Grow.Gable.{kind} GableAtlas{t}.stock {name(t)} {centre(m)} R := by',
            '  intro R h','  simp only [tripods,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join('rfl' for _ in U)]
    out += [f'  · exact {b}.aim' for b in U]
    emit(nm,out+['',f'end {nm}'])


def main():
    for m in sorted(set(COMMON.values())):
        stock(m)
    for t in TYPES:
        for j in range(22):
            series(t,j)
        points_all(t)


if __name__=='__main__':
    from lean_packets import main as ledgers
    check(ledgers)
