"""The deficient four-port centre and two branches through four-port hubs at ten."""
from functools import cache
from itertools import combinations
from lean_cold import shelves
from nine_frames import seats, tables, transforms, match
from lean_nine_centers import (obstructions, intro, supports, seat, arr, pose, tag_list,
                               port_list, nodes, opt_order, row)
from lean_shores import header, save, check, usable_ids, stamp, arm_ref
from lean_wide_caps import longarms, arm, needed
from lean_nine_arms import extra


def emit(n,out):
    save('lean_shore_long',n,out)


@cache
def setting(j):
    C=shelves(4)[j]
    seats_at,_=seats(C,2)
    S=[s for s,i,t in seats_at]
    G=list(transforms(C,set(C)))
    pairs=[]
    for u,v in combinations(range(len(S)),2):
        if not any((match(S[u],S[x],g) and match(S[v],S[y],g))
                   for l,r in pairs for x,y in ((l,r),(r,l)) for g in G):
            pairs.append((u,v))
    return C,S,G,pairs


@cache
def pairs30():
    rows=[]
    for j in range(6):
        c,S,G,pairs=setting(j)
        for u,v in pairs:
            s,t=S[u],S[v]
            same=[g for g in G if match(s,s,g) and match(t,t,g)]
            swap=[g for g in G if match(s,t,g) and match(t,s,g)]
            assert len(same)==1 and len(swap)<=1
            rows.append((len(rows),j,c,s,t,u,v,None,None,swap,None))
    assert len(rows)==8
    return rows


@cache
def used30():
    return sorted({i for n,j,c,s,t,*_ in pairs30()
                   for v in (s,t) for i in usable_ids(c,v,longarms())})


@cache
def new_arms():
    return sorted(set(used30())-set(needed())-set(extra('W')))


def name_arm(i):
    if i in new_arms():
        return f'ShoreArm30x{new_arms().index(i)//3}',f'NewChain30x{i}.limb'
    return arm_ref('W',i)


def supply():
    bounds={}
    for i in new_arms():
        n,_=name_arm(i)
        t=arm(3,i,longarms()[i]).replace(f'ReachWx{i}',f'NewChain30x{i}')
        bounds.setdefault(n,header('LongRows','TailsW')).append(t)
    for n,out in bounds.items():
        emit(n,out)


def center(j):
    name=f'Docks30c{j}'
    H=f'cells4x{j}'
    C,S,G,pairs=setting(j)
    sizes,fields,view=tables(C)
    m=sizes[2]
    ports,tags=obstructions(C,S,2,0)
    out=header('ShorePrices','FourFloors',f'ColdChart4x{j}')
    out+=['open Charge',f'namespace {name}',f'open CChart4x{j}','']
    out+=intro(H)
    var='x' if ports else '_x'
    out+=[tag_list(tags),port_list(m,ports),
          f'def place ({var} : Fin {m}) : Seat := '+
          ''.join(f'if x.val={i} then {seat(s)} else ' for (i,d),s in zip(ports,S))+'((0,0),0)',
          'def choices : List (Seat × Seat) := '+arr('('+seat(S[u])+','+seat(S[v])+')' for u,v in pairs),
          'def poses : List Pose := '+arr(map(pose,G)),'',
          'theorem pruning : Pruned order 2 tags posts := by',
          '  refine ⟨geometry.law,?_,?_⟩','  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem placed : ∀ x ∈ posts, SeatsAt {H} mesh.block [x] [place x.1] := by',
          '  unfold SeatsAt','  decide +kernel','',
          f'theorem checked : PairDesk {H} true 2 0 tags posts place choices poses := by',
          *supports(S,pairs,C,'true'),'',
          'theorem cover {Z : Stock}',
          f'    (z : ∀ p ∈ choices, JoinsAt Z {H} p.1 p.2 addW addW) :',
          f'    Books.LongRoute Z {H} :=',
          '  Books.long_route (geometry.identify (by decide) shell) pruning placed checked z','']
    for u in sorted({i for p in pairs for i in p}):
        i=ports[u][0]
        s=S[u]
        out += [f"""theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by
  apply mesh.socket_at (s:={seat(s)}) geometry.layout
  · decide +kernel
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
"""]
    for u,v in pairs:
        s,t=S[u],S[v]
        i,r=ports[u][0],ports[v][0]
        assert (s[1]%2,t[1]%2)==(ports[u][1],ports[v][1])
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        idx=f'{u}x{v}'
        for title,a,d in [('lo',full,0),('first',full^(1<<i),1),('last',full^(1<<r),1),('hi',z,2)]:
            bins,rs=nodes(*view,start=(a,z),choose_order=opt_order)
            assert not any(bins[:d]), (j,u,v,title)
            out += [f'def {title}{idx} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        out += [f'theorem center{idx} : Credit {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) 2 := by',
                f'  refine geometry.four (s:={seat(s)}) (t:={seat(t)}) (Y:=first{idx}) (Z:=last{idx})',
                f'    socket{i} socket{r} ?_ ?_ ?_ lo{idx} hi{idx} ?_ ?_ ?_ ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','']
    emit(name,out+['end '+name,''])


def main():
    for j in range(6):
        center(j)
    supply()
    stamp('W','addW',longarms(),used30())
    print('Tree 30 arms',len(used30()),'new bounds',len(new_arms()))


if __name__=='__main__':
    check(main)
