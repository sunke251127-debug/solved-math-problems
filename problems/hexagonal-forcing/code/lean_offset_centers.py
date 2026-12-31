"""Twenty-three ordered seat pairs for paths and their local prices.
Only five right-hand sockets up to lattice isometry need separate shelves.
"""
from lean_offset_rooms import check, save, start, info, sectors
from lean_offset_bodies import seat, stem, base, points, arr
from lean_wide_centers import tables, port, nodes, row, opt_order, options
from lean_wide_caps import rawports
from terminal import closed


def emit(n, lines):
    save('lean_offset_centers', n, lines)


def orders(j):
    S = info(j)[1]
    return [(u,t) for r,t in sectors() if j == r for u in range(len(S)) if u != t]


def pair(j,u,t):
    S = info(j)[1]
    return '('+seat(S[u])+','+seat(S[t])+')'


def peel(j,u):
    C, S = info(j)
    rem = set(C)-port(*S[u])
    visit = [min(rem)]
    rem.remove(visit[0])
    while rem:
        x = min(rem & closed(visit))
        visit.append(x)
        rem.remove(x)
    return points(visit[::-1])


def setup(j):
    n = f'PathPorts{j}'
    H = base(j)
    A = stem(j)
    pairs = orders(j)
    C,S = info(j)
    out = start('OrderCredit', 'PortOrder12', 'ForkTurns'+str(j), 'WideCenter'+str(j))
    out += [f'namespace {n}', f'open Saddle Picks{A} WideCenter{j}', '',
            'def used : List (Seat × Seat) := '+arr(pair(j,u,t) for u,t in pairs), '',
            f'theorem routes : PortOrder {H} Fixed3{A}.sites used poses := by',
            '  unfold PortOrder', '  decide +kernel', '',
            'theorem split : used.Pairwise (PathSplit poses) := by',
            '  unfold PathSplit', '  decide +kernel', '']
    ids = dict((x,i) for x,i,*_ in rawports(j))
    for u,s in enumerate(S):
        out += [f'theorem safe{u} : SafePort {H}.toFinset (Seat.cap {seat(s)}).toFinset :=',
                f'  check_safe (L:={peel(j,u)}) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
                '', f'theorem solid{u} : SolidOn {H}.toFinset (Seat.cap {seat(s)}).toFinset :=',
                f'  geometry.solid_on socket{ids[s]}', '']
    emit(n, out+['end '+n])


def fee_name(j,u,t):
    return f'PathRate{j}p{u}{t}'


def fee(j,u,t):
    H = base(j)
    n = fee_name(j,u,t)
    C,S = info(j)
    a = pair(j,u,t)
    out = start(f'PathPorts{j}')
    out += [f'namespace {n}', f'open Saddle Charge C{H} WideCenter{j} PathPorts{j}', '']
    z = ''
    if (u,t) in options(j):
        z = f'center{u}{t}'
    elif (t,u) in options(j):
        z = f'center{t}{u}.reverse'
    else:
        s,v = S[u],S[t]
        ids = dict((x,i) for x,i,*_ in rawports(j))
        i,r = ids[s],ids[v]
        sizes,_,view = tables(C)
        m = sizes[2]
        full = (1<<m)-1
        omit = full ^ (1<<i | 1<<r)
        for title,b,d in [('low',full,1), ('one',full^(1<<i),2),
                          ('two',full^(1<<r),2), ('high',omit,3)]:
            bins,rs = nodes(*view,start=(b,omit),choose_order=opt_order)
            assert not any(bins[:d])
            out += [f'def {title} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        out += [f'theorem price : Credit {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                f'    (Seat.cap {seat(v)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(v)} : Seat).2) 3 := by',
                f'  refine geometry.four (s:={seat(s)}) (t:={seat(v)}) (Y:=one) (Z:=two)',
                f'    socket{i} socket{r} ?_ ?_ ?_ low high ?_ ?_ ?_ ?_ ?_ ?_',
                '  · unfold simple; decide +kernel', '  · unfold simple; decide +kernel',
                '  all_goals decide +kernel', '']
        z = 'price'
    out += [f'theorem core : PathCore {H} {a} :=',
            f'  ⟨ForkTurns{j}.base,{z},solid{u},solid{t},safe{u},safe{t}⟩', '',
            f'theorem fixed : PathTest Picks{stem(j)}.poses {a} := by',
            '  unfold PathTest', '  decide +kernel', '', 'end '+n]
    emit(n, out)


def main():
    for j in (0,1,3):
        setup(j)
        for u,t in orders(j):
            fee(j,u,t)


if __name__=='__main__':
    check(main)
