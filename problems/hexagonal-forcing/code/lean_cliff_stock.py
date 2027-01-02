"""The four possible left branches with 29 cells on side 29/37.
Normalize the first contact, build the inner body and then restore
a two-way terminal using the ten checked rooms. A body is allowed to
have more than one construction. A single valid construction suffices
to price it, but coverage checks all of them.
"""
from functools import cache
from nine_frames import spec, stock, usable_ids, turn, bump, Posts, Hub, port, O, centres
from lean_capes import closed, dominoes, front, save, check, points, data
from lean_catalogue8 import base, stem, seat, arr
from lean_offset_bodies import ordered, tile, normalize, inverse, pose, start
from lean_join import rooms
from lean_six_tips import all_tails, all_bodies, mod, need
from lean_nine_arms import deep_proof, flat_proof
from lean_cape_pages import combine


TYPES=(11,25,26,31)
TINY=[O,(1,0),(0,1),(-1,0),(0,-1)]
WIDTH=25


def emit(n,out):
    save("lean_cliff_stock",n,out)


@cache
def cases(t):
    # Centre expression, centre module, centre vertices, ordered seats,
    # leaf arity, and an optional proof of the fixed centre contribution.
    W=[]
    if t==25:
        for j in range(5):
            for n,s,r in ordered(j):
                m='Vault'+stem(j)
                for d in range(2):
                    pr=None if n is None else m+'.center'+str(n)+('.reverse' if d else '')
                    W.append((base(j),m,tile(j),r if d else s,s if d else r,2,pr))
    if t==26:
        W.append(('cliffTiny','CliffTiny',TINY,(O,0),(O,3),6,'CliffUnit.center'))
    if t==31:
        for k in 'BC':
            W.append(('hubCells','VaultH',Hub,Posts['A'],Posts[k],4,'VaultH.center'+str(20+int(k=='C'))))
    return W


@cache
def tested(t,j):
    H,m,C,s,r,k,pr=cases(t)[j]
    A=[p for p in C if p not in port(*r)]
    L=[]
    for x in all_tails(k):
        z=turn(x,r)
        L.append(bump(A,z) or [normalize(C+z,s,f) for f in (False,True)])
    return L


@cache
def bodies(t):
    if t==11:
        B=all_bodies(7)
        return B,{},[None]*len(B)
    witness={}
    for j,(*_,pr) in enumerate(cases(t)):
        for i,Z in enumerate(tested(t,j)):
            if isinstance(Z,str):
                continue
            for f,x in enumerate(Z):
                witness.setdefault(x,None)
                if pr is not None and witness[x] is None:
                    witness[x]=(j,i,bool(f))
    B=sorted(witness)
    assert len(B)=={25:332,26:58,31:168}[t]
    assert all(len(X)==25 for X in B)
    return B,{x:i for i,x in enumerate(B)},[witness[x] for x in B]


def edges(t):
    return range(0,len(bodies(t)[0]),WIDTH)


def group(t,p):
    return 'CliffIn'+str(t)+'g'+str(p)


def left(t):
    return 'CliffIn'+str(t)


def body(t,i):
    return f'branch7row{i}' if t==11 else f'{left(t)}.b{i}'


def setin(t):
    return 'branch7' if t==11 else left(t)+'.stock'


def inside(t):
    B=bodies(t)[0]
    n=left(t)
    joins=[]
    for p in edges(t):
        out=start('Leaves7' if t==11 else 'TailCheck')
        I=range(p,min(p+WIDTH,len(B)))
        if t!=11:
            out+=[f'def {body(t,i)} : List Pt := {points(B[i])}' for i in I]
        ident=f'{n}.part{p}'
        out += [f'def {ident} : Stock := '+arr(body(t,i) for i in I),'']
        emit(group(t,p),out)
        joins.append(ident)
    out=start(*(group(t,p) for p in edges(t)))
    if t==11:
        out+=[f'theorem {n}.join : branch7='+' ++ '.join(joins)+' := by rfl']
    else:
        out+=[f'def {setin(t)} : Stock := '+' ++ '.join(joins)]
    emit(n,out)


def border(t,j):
    return f'CliffFringe{t}n{j}'


def direction(t,j):
    H,m,C,s,r,k,_=cases(t)[j]
    S=setin(t)
    L=tested(t,j)
    index=bodies(t)[1]
    tags=[x if isinstance(x,str) else f'.keep {index[x[0]]} {index[x[1]]}' for x in L]
    a,b=[pose((*s,f)) for f in (False,True)]
    name=border(t,j)
    out=start('ProofBody12',left(t),m,'Tails'+str(k))
    cuts=[i for i,z in enumerate(tags) if z.startswith('.keep')][10::10]+[len(tags)]
    first=0
    parts=[]
    for stop in cuts:
        nm=name+'f'+str(first)
        parts.append(nm)
        choices=arr(f'add{k}row{i}' for i in range(first,stop))
        out += [f'private theorem {nm} : PathFringe {H} {seat(s)} {seat(r)} {S} {choices} :=',
                f'  on_fringe {a} {b} {arr(tags[first:stop])} (by decide +kernel)','']
        first=stop
    out+=[f'theorem {name}_ok : PathFringe {H} {seat(s)} {seat(r)} {S} add{k} :=',
          '  '+combine(parts,'PathFringe.append')]
    emit(name,out)


def frontier(t):
    entries=cases(t)
    if not entries:
        return
    for j in range(len(entries)):
        direction(t,j)
    out=start('CliffMenu' if t==25 else 'FarMenu',*(border(t,j) for j in range(len(entries))))
    if t==25:
        z=0
        for j in range(5):
            L=ordered(j)
            out += [f'theorem cliffAt{stem(j)} : PortPairsSmall {base(j)} Picks{stem(j)}.pairs {setin(t)} := by',
                    '  intro x h',
                    f'  simp only [Picks{stem(j)}.pairs,List.mem_cons,List.not_mem_nil,or_false] at h',
                    '  rcases h with '+'|'.join('rfl' for _ in L)]
            out += [f'  · exact ⟨{border(t,z+2*i)}_ok,{border(t,z+2*i+1)}_ok⟩' for i in range(len(L))]
            out += ['']
            z+=2*len(L)
        assert z==len(entries)
    if t==31:
        out += [f'theorem cliffAtH (s : Seat) (f : s=postB ∨ s=postC) :',
                f'    PathFringe hubCells postA s {setin(t)} add4 := by',
                '  rcases f with rfl|rfl']+[f'  · exact {border(t,j)}_ok' for j in range(2)]
    if t!=26:
        emit('CliffFringe'+str(t),out)


@cache
def board(t,p):
    B=bodies(t)[0]
    L=[]
    K=[]
    for h,(T,s) in enumerate(rooms()):
        tags=[]
        for i,X in enumerate(B[p:p+WIDTH],p):
            Y=turn(X,s)
            flag=bump([v for v in Y if v!=s[0]],[O]+T)
            if not flag:
                Z=Y+[v for v in T if v not in front]
                assert len(set(Z))==len(Z)==27 and O not in closed(Z)
                flag=f'.save {len(L)}'
                L.append((h,i,Z))
            tags.append(flag)
        K.append(tags)
    return L,K


def right(t):
    return 'CliffOut'+str(t)


def part(t,p):
    return right(t)+'g'+str(p)


def row(t,p,m):
    return f'{right(t)}.y{p}a{m}'


@cache
def indices(t):
    return [(p,m) for p in edges(t) for m in range(len(board(t,p)[0]))]


def item(t,i):
    return row(t,*indices(t)[i])


@cache
def tails(t):
    Z=[e[2] for p in edges(t) for e in board(t,p)[0]]
    assert len(Z)==len({frozenset(x) for x in Z})=={11:868,25:1724,26:472,31:904}[t]
    return Z


def outer(t,p):
    L,K=board(t,p)
    H=right(t)
    out=start('ProofBody12',group(t,p))
    out += [f'def {row(t,p,m)} : List Pt := {points(Z)}' for m,(_,_,Z) in enumerate(L)]
    out+=['',f'def {H}.part{p} : Stock := '+arr(row(t,p,m) for m in range(len(L))),
          '',f'def {H}.marks{p} : List (List Mark) := [','  '+',\n  '.join(map(arr,K))+']','',
          f'theorem {H}.check{p} : TailList {left(t)}.part{p} {H}.part{p} :=',
          f'  tails_of_review (K:={H}.marks{p}) (by decide +kernel)']
    emit(part(t,p),out)


def whole(t):
    H=right(t)
    out=start(left(t),*(part(t,p) for p in edges(t)))
    out += [f'def {H}.stock : Stock := '+' ++ '.join(f'{H}.part{p}' for p in edges(t)),
            '',f'theorem {H}.checked : TailList {setin(t)} {H}.stock := by']
    if t==11:
        out+=['  rw [CliffIn11.join]']
    out+=['  exact '+combine([f'{H}.check{p}' for p in edges(t)],'TailList.merge')]
    emit(H,out)


@cache
def used(t):
    return sorted({i for j in range(5) for C,S,P in [spec("SF",j)]
                   for u,_ in P for i in usable_ids(C,S[u],tails(t))})


def source(t,i):
    p,m=indices(t)[i]
    h,a,_=board(t,p)[0][m]
    return bodies(t)[2][a]


def blocks(t):
    inside(t)
    frontier(t)
    for p in edges(t):
        outer(t,p)
    whole(t)
    I=used(t)
    print(t,len(tails(t)),len(I),sum(source(t,i) is None for i in I))


def main():
    for t in TYPES:
        blocks(t)


if __name__=="__main__":
    from lean_packets import main as ledgers
    check(ledgers)
