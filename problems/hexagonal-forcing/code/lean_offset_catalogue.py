"""Path and end classes of order twelve. Prove each ordered pair of
sockets separately. The two counts are kernel reductions on masks whose
meaning and exactness are proved by the imported modules.
"""
from functools import cache
from lean_offset_centers import orders, fee_name, pair, base, stem, arr
from lean_offset_short import panes, label
from lean_offset_shelves import begin, main_name, union_name, all_items, save, check, mask, closed


def emit(n, lines):
    save('lean_offset_catalogue', n, lines)


@cache
def halos(j,t,k):
    return [int(mask(closed(y)),16) for y in all_items(j,t,k)]


@cache
def values(j,u,t,k):
    Y = halos(j,t,k)
    L = [int(mask(x),16) for x in panes(j,u)]
    return [sum(not (x & y) for y in Y) for x in L]


def matrix(j,u,t):
    n = f'PathCross{j}p{u}{t}'
    c = fee_name(j,u,t)
    H = base(j)
    m = label(j,u)
    x, y = [main_name(j,t,k) for k in (6,8)]
    p = union_name(j,t)
    a, b = [sum(values(j,u,t,k)) for k in (6,8)]
    out = begin('PathCounts12', 'TagMatrix', c, m, p)
    out += ['namespace '+n, '',
            f'theorem six : countRows false {m}.panes {x}.panes={a} := grid_exact (by decide +kernel)',
            f'theorem eight : countRows false {m}.panes {y}.panes={b} := grid_exact (by decide +kernel)','',
            f'def entry : Track := track {H} {pair(j,u,t)}',
            f'  {m}.panes {x}.panes {y}.panes {a} {b}', '',
            f'theorem valid : GoodTrack {H} OuterPath6.stock OuterPath8.stock entry :=',
            f'  good_track (P:=Picks{stem(j)}.poses)',
            f'    ⟨{c}.core,{m}.shelf,{m}.masks,ForkTurns{j}.turns,{c}.fixed⟩',
            f'    {p}.both six eight', '', 'end '+n]
    emit(n,out)
    return n,a,b


def page(j):
    n = f'PathPage{j}'
    C = [matrix(j,u,t) for u,t in orders(j)]
    a = sum(x for _,x,_ in C)
    b = sum(y for _,_,y in C)
    H = base(j)
    out = begin(*[q for q,_,_ in C])
    out += ['namespace '+n, 'def tracks : List Track := '+arr(q+'.entry' for q,_,_ in C), '',
            f'def page := joinTrack {H} Fixed3{stem(j)}.sites tracks (fun b => if b then {b} else {a})', '',
            'theorem verified : PageProof OuterPath6.stock OuterPath8.stock page := by',
            f'  refine joinTrack_ok (by simp [bests3]) ForkTurns{j}.turns ?_ rfl',
            f'    PathPorts{j}.split PathPorts{j}.routes (by intro b; cases b <;> rfl)',
            '  intro p h',
            '  simp only [tracks,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join(['rfl']*len(C))]
    out += ['  · exact '+q+'.valid' for q,_,_ in C]+['', 'end '+n]
    emit(n, out)
    print(j,a,b,[(u,t,len(panes(j,u)),x,y) for (u,t),(_,x,y) in zip(orders(j),C)])
    return a,b


def main():
    pages = [page(j) for j in (0,1,3)]
    assert tuple(map(sum,zip(*pages))) == (380491,265436)


if __name__ == '__main__':
    check(main)
