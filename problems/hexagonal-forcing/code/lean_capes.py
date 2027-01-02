"""Central clips with two zero-weight sockets.

A pair is excluded by a legal state with too few remaining pins.  Surviving
ordered pairs are quotiented only by actual isometries of that centre, allowing
reversal precisely when the two terminal lists coincide.  All geometry, costs,
and pruning claims in the output are checked in Lean.
"""
from functools import cache
from itertools import combinations, permutations
from lean_cold import shelves
from nine_frames import seats, tables, transforms, match
from lean_nine_centers import (obstructions, intro, supports, seat, arr, pose, tag_list,
                               port_list, nodes, opt_order, row)
from lean_shores import (header, save, check, usable_ids, data, front, points, sets,
                         arm_ref, port, bump, turn, map_S)
from lean_room_rays import inertia
from terminal import closed


@cache
def model(a):
    if a==4:
        return 10,4,'6','6',shelves(10)
    from nine_frames import centres
    q,l,r={2:(4,'P8','P10'),3:(6,'P10','6'),5:(8,'P8','6')}[a]
    return q,q//2-1,l,r,centres(q)


def stock(label):
    if label=='6':
        return sets()[6]
    from nine_frames import stock as tails
    return tails(label)


@cache
def basis(a,j):
    if a==2:
        return 'hubCells'
    if a==3:
        from lean_catalogue8 import base
        return base(j)
    return f'cells{model(a)[0]}x{j}'


@cache
def setting(a,j):
    q,cost,left,right,book=model(a)
    C=book[j]
    if a==2:
        from nine_frames import spec
        C,S,pairs=spec('HD',0)
        return C,S,list(transforms(C,set(C))),pairs
    L,states=seats(C,0)
    S=[s for s,i,t in L]
    G=list(transforms(C,set(C)))
    pairs=[]
    for u,v in permutations(range(len(S)),2):
        m=(1<<L[u][2]) | (1<<L[v][2])
        if any((p & ~m).bit_count()<cost for f,p in states):
            continue
        if any((match(S[u],S[x],g) and match(S[v],S[y],g))
               for l,r in pairs for x,y in ([(l,r),(r,l)] if left==right else [(l,r)]) for g in G):
            continue
        pairs.append((u,v))
    return C,S,G,pairs


@cache
def window(a,j,t,label):
    C,S,_,_=setting(a,j)
    return usable_ids(C,S[t],stock(label))


@cache
def stages(a,j):
    C,S,G,pairs=setting(a,j)
    q,k,left,right,_=model(a)
    out=[]
    for u,v in pairs:
        ix=window(a,j,u,left)
        iy=window(a,j,v,right)
        if not ix or not iy:
            out.append((u,v,ix,iy,None))
            continue
        A=[g for g in G if match(S[u],S[u],g) and match(S[v],S[v],g)]
        B=[g for g in G if match(S[u],S[v],g) and match(S[v],S[u],g)]
        assert len(A)==1 and len(B)<=1
        ex=B[0] if B and left==right else None
        if ex:
            assert left==right
            goal=[map_S(turn(stock(left)[i],S[u]),ex) for i in ix]
            iy=sorted(iy,key=lambda i:goal.index(set(turn(stock(right)[i],S[v]))))
            assert [set(turn(stock(right)[i],S[v])) for i in iy]==goal
        out.append((u,v,ix,iy,ex))
    return out


@cache
def feet(a):
    return [j for j in range(len(model(a)[4])) if any(A and B for _,_,A,B,_ in stages(a,j))]


@cache
def tips(a,side):
    return sorted({i for j in feet(a) for x in stages(a,j)
                   if x[2] and x[3] for i in x[2+side]})


def dominoes(U):
    A=set(U)
    seen=[]
    for p in sorted(A):
        for i in range(6):
            cap=port(p,i)
            if cap<=A and closed(cap)&A==cap|{p}:
                seen.append((p,i))
    return seen


def emit(n,out):
    save('lean_capes',n,out)


def start(*mods):
    return header(*mods)+['open Charge Saddle Saddle.Gauge Shores',
                           'set_option maxRecDepth 30000','set_option maxHeartbeats 55000000','']


def arm_mark(label,i):
    return f'CapeTip{label}x{i//6}',f'approved{label}x{i}'


def arm_certificates(label,ids):
    parts={}
    for i in ids:
        name,_=arm_mark(label,i)
        parts.setdefault(name,[]).append(i)
    for name,rows in parts.items():
        out=start('BudMask',*sorted({arm_ref(label,i)[0] for i in rows}))
        for i in rows:
            ref=f'add{label}row{i}'
            U=stock(label)[i]
            u,g=data(U)
            slots=dominoes(set(U)|front)
            assert len(slots)==5
            cap=arr(map(seat,slots))
            _,test=arm_mark(label,i)
            out += [f'theorem {test} : EndProof {ref} 3 5 := by',
                    f'  apply certified_end (C:={cap}) {arm_ref(label,i)[1]}',
                    f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                    '  decide +kernel','']
        emit(name,out)


def place_name(a,j):
    return f'CapeBase{a}x{j}'


def frame(a,j):
    q,k,left,right,book=model(a)
    name=place_name(a,j)
    H=basis(a,j)
    C,S,G,pairs=setting(a,j)
    sizes,fields,view=tables(C)
    m=sizes[2]
    ports,tags=obstructions(C,S,k,2)
    assert len(S)==q
    rev=str(left==right).lower()
    out=start('BudVenue','BudMask',f'ColdChart{q}x{j}',*(['Grid8'] if a==5 else []))
    out += [f'namespace {name}',f'open CChart{q}x{j}','']
    out+=intro(H)
    out += [tag_list(tags),port_list(m,ports),
          f'def place (x : Fin {m}) : Seat := '+
          ''.join(f'if x.val={i} then {seat(s)} else ' for (i,d),s in zip(ports,S))+'((0,0),0)',
          'def choices : List (Seat × Seat) := '+arr('('+seat(S[u])+','+seat(S[v])+')' for u,v in pairs),
          'def motions : List Pose := '+arr(map(pose,G)),'',
          'theorem pruning : Pruned order 0 tags posts := by',
          '  refine ⟨geometry.law,?_,?_⟩','  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem placed : ∀ x ∈ posts, SeatsAt {H} mesh.block [x] [place x.1] := by',
          '  unfold SeatsAt','  decide +kernel','',
          f'theorem checked : PairDesk {H} {rev} {k} 2 tags posts place choices motions := by',
          *supports(S,pairs,C,rev),'',
          'theorem cover {Z : Stock}',
          f'    (z : ∀ p ∈ choices, JoinsAt Z {H} p.1 p.2 add{left} add{right}) :',
          f'    Books.Venue add{left} add{right} Z {k} {H} :=',
          ('  Books.venue_works '+('(fun _ => rfl)' if left==right else '(by simp)')+' (geometry.identify (by decide) shell) pruning placed checked z'),'']
    valid=[(u,v) for u,v,A,B,_ in stages(a,j) if A and B]
    if not valid:
        emit(name,out+['end '+name])
        return
    assert set(S)==set(dominoes(C))
    out+=['def available : List Seat := '+arr(map(seat,S)),'',
          f'theorem sockets : Buds {H} {H}.toFinset {q} available := by decide +kernel','',
          f'theorem turns : AllTurns {H} motions := by','  apply all_turns (by decide +kernel)',
          '  unfold Survey','  decide +kernel','']
    for u in sorted({i for p in valid for i in p}):
        i=ports[u][0]
        s=S[u]
        out += [f"""theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by
  apply mesh.socket_at (s:={seat(s)}) geometry.layout
  · decide +kernel
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
"""]
    for u,v in valid:
        s,t=S[u],S[v]
        i,r=ports[u][0],ports[v][0]
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        idx=f'{u}x{v}'
        bins,rs=nodes(*view,start=(full,z),choose_order=opt_order)
        assert not any(bins[:k])
        out += [f'def bound{idx} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','',
                f'theorem center{idx} : Central {H}.toFinset (Saddle.cap {seat(s)}) (Saddle.cap {seat(t)})',
                f'    (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) {k} := by',
                f'  refine geometry.center (s:={seat(s)}) (t:={seat(t)})',
                f'    socket{i} socket{r} ?_ ?_ ?_ bound{idx} ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','']
    emit(name,out+['end '+name])


def main():
    for j in range(len(model(4)[4])):
        frame(4,j)
    arm_certificates('6',sorted(set(tips(4,0)+tips(4,1))))


if __name__=='__main__':
    check(main)
