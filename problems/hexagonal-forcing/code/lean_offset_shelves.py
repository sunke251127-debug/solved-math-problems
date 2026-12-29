"""Right-side placements for two kinds of path, in a common coordinate system.
The kernel checks masks, non-intersection, lengths and pin certificates.
"""
from lean_centre12 import seat, points, closed
from lean_long_frames import mask
from lean_offset_rooms import (check, save, start, admission, part, flats, row, arr, prefix,
                                info, ranges, sectors)


def emit(n, lines):
    save('lean_offset_shelves', n, lines)


def begin(*mods):
    return start(*mods)+['open Saddle', '']


def label(j, t, k, p):
    return f'PathRack{j}t{t}k{k}p{p}'


def combined(names, attr, op):
    s = names[0]+'.'+attr
    for n in names[1:]:
        s = f'({s}.{op} {n}.{attr})'
    return s


def core(j):
    return 'best3_'+str(j)


def fixed(j):
    return 'Fixed3'+chr(65+j)


def cells(Y, i):
    return '⟨'+points(Y)+f',{i},{mask(Y)},{mask(closed(Y))}⟩'


def segment(j, t, k, p):
    w = label(j,t,k,p)
    s = info(j)[1][t]
    L, trace = admission(k,p,j,t)
    a = core(j)
    n = part(k,p)
    out = begin('PinsChecked12', fixed(j), n+'Cost' if L else n)
    out += ['namespace '+w, f'def site : Seat := {seat(s)}', '']
    for i, (m,Y) in enumerate(L):
        assert all(-15<=x<31 and -23<=y for x,y in Y)
        out.append(f'def panel{i} : Panel := '+cells(Y,i))
    out += ['def panes : List Panel := '+arr('panel'+str(i) for i in range(len(L))), '']
    proof = 'OuterShelf.none screen'
    if L:
        v = 'DeepPins.nil site 5'
        for i, (m,Y) in reversed(list(enumerate(L))):
            u = row(k,p,m)
            v = (f'pin_panel (s:=site) (X:={u}) panel{i} {u}_credit\n    '
                 f'(by decide +kernel) (\n    {v})')
        out += ['theorem pins : DeepPins site 5 panes :=','  '+v, '',
                f'theorem exact_block : allPanels {a} site 44 panes=true := by decide +kernel',
                f'theorem valid : RatedBlock {a} site panes := RatedBlock.from_rows pins exact_block', '']
        proof = 'valid.accept screen'
    out += ['def trace : List Mark := '+arr(trace), '',
            f'theorem screen : Accepts {a} site {flats(k,p)} panes :=',
            '  accepts_of trace (by decide +kernel)', '',
            f'theorem shelf : OuterShelf {a} site {flats(k,p)} panes :=',
            '  '+proof, '', 'end '+w]
    emit(w, out)
    return w


def main_name(j, t, k):
    return f'PathRack{j}t{t}k{k}'


def union_name(j, t):
    return f'PathRack{j}t{t}'


def all_items(j, t, k):
    return [Y for p in ranges(k) for m,Y in admission(k,p,j,t)[0]]


def whole(j,t,k):
    tag = main_name(j,t,k)
    s = info(j)[1][t]
    cuts = [segment(j,t,k,p) for p in ranges(k)]
    out = begin(prefix(k), *cuts)
    out += [f'namespace {tag}', f'def site : Seat := {seat(s)}',
            'def panes : List Panel := '+' ++ '.join(n+'.panes' for n in cuts),'',
            f'theorem shelf : OuterShelf {core(j)} site {prefix(k)}.stock panes :=',
            '  '+combined(cuts, 'shelf', 'merge'), '', 'end '+tag]
    emit(tag,out)
    return tag


def double(j,t):
    x, y = [whole(j,t,k) for k in (6,8)]
    s = info(j)[1][t]
    n = union_name(j,t)
    V = all_items(j,t,6)+all_items(j,t,8)
    keys = [sum((a+43*b)**3 for a,b in Y) for Y in V]
    assert min(keys) >= -4294967296
    width = next(z for z in range(12, 32)
                 if len({(v+4294967296) % 2147483647 % (1<<z) for v in keys}) == len(V))
    out = begin(x,y)
    out += [f'namespace {n}', f'def site : Seat := {seat(s)}', '',
            f'theorem both : DoubleShelf {core(j)} site OuterPath6.stock OuterPath8.stock',
            f'    {x}.panes {y}.panes := by',
            f'  refine ⟨{x}.shelf,{y}.shelf,?_⟩',
            '  apply List.Nodup.of_map (fun z : ℤ => z + 4294967296)',
            f'  apply sparse_keys {width}', '  decide +kernel', '', 'end '+n]
    emit(n,out)
    return len(V)


def main():
    sizes = [double(j,t) for j,t in sectors()]
    assert sizes == [873,454,221,926,456]


if __name__ == '__main__':
    check(main)
