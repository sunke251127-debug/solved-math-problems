"""Marked sockets for forks. Reuse the order-eleven boards for long arms."""
from functools import cache
from lean_centre12 import save, check, header, seat, points, arr, closed, bump, turn, port
from lean_fork_tables import grid, tile, options
from lean_wide_caps import info, sets
from lean_wide_frames import plate
from lean_long_frames import mask


def start(*names):
    return header(*names)+['set_option maxHeartbeats 40000000',
                           'set_option maxRecDepth 28000', 'open Saddle', '']


@cache
def short(j, t):
    c, S = grid(j)
    H = tile(j)
    s = S[t]
    rem = [p for p in c if p not in port(*s)]
    hits = [bump(rem, turn(x, s)) for x in sets()[6]]
    keep = [i for i, z in enumerate(hits) if not z]
    X = [turn(sets()[6][i], s) for i in keep]
    trace = [z or f'.save {keep.index(i)}' for i, z in enumerate(hits)]
    n = f'ForkShort{j}p{t}'
    out = start('ThreeShelf', 'Fixed3'+chr(65+j),
                *[f'Arms6G{i}' for i in range(4)], *[f'Tips6G{i}' for i in range(7)])
    out += [f'namespace {n}', f'def site : Seat := {seat(s)}', 'def panes : List Panel := [',
            '  '+',\n  '.join('⟨'+points(x)+f',{i},{mask(x)},{mask(closed(x))}⟩'
                             for i, x in enumerate(X))+']', '']
    p = 'BoardLimbs.nil site 3'
    for i, d in reversed(list(enumerate(keep))):
        x = X[i]
        p = (f'BoardLimbs.add (s:=site) (X:=add6row{d}) (j:={i}) '
             f'(u:={mask(x)}) (v:={mask(closed(x))})\n    Arm6x{d}.ready (\n    {p})')
    out += ['theorem limb : BoardLimbs site 3 panes :=', '  '+p, '',
            f'def trace : List Mark := {arr(trace)}', '',
            f'theorem shelf : SmallShelf {H} site panes := by',
            '  refine ⟨⟨?_,limb⟩,accepts_of trace ?_,?_,?_⟩',
            '  · unfold Panel.facts Panel.ok;decide +kernel',
            '  all_goals decide +kernel', '', f'end {n}']
    save('lean_fork_shelves', n, out)
    return n, X


def reuse(j, t):
    c, S = grid(j)
    u = info(j)[1].index(S[t])
    return plate(j, u)


@cache
def long(j, t):
    n, X, _ = reuse(j, t)
    name = f'ForkLong{j}p{t}'
    H = tile(j)
    out = start('Ranks12', n)
    out += [f'namespace {name}', f'abbrev site := {n}.site', f'abbrev panes := {n}.panes', '',
            f'theorem shelf : Saddle.Shelf {H} site panes := by',
            f'  refine ⟨{n}.board,{n}.screen,?_,?_⟩',
            '  all_goals decide +kernel', '', f'end {name}']
    save('lean_fork_shelves', name, out)
    return name, X


def main():
    for j in (0, 1, 3):
        print('Short', j, [len(short(j, i)[1]) for i in sorted({v for _, x, y in options(j) for v in (x, y)})])
        print('Long', j, [len(long(j, i)[1]) for i in sorted({t for t, _, _ in options(j)})])


if __name__ == '__main__':
    check(main)
