"""The two oriented, two-area branches at the long side of an order-12 path.
Every exclusion uses a specific contact. Every retained branch is shown
in both orientations. The lower bound is transported from a single
centre certificate and a terminal-leaf certificate.
"""
from functools import cache
from lean_centre12 import save, check, header, seat, arr, pose, points
from lean_wide_caps import transform, O, port, turn, bump, sets
from lean_catalogue8 import frames, centers_list, base, stem, map_S
from lean_six_tips import mod, addmod
from lean_join import rooms, front

WIDTH = 35


def name(k):
    return 'InnerPath'+str(k)


def emit(n, lines):
    save('lean_offset_bodies', n, lines)


def start(*mods):
    return header(*mods)+['set_option maxHeartbeats 48000000',
                           'set_option maxRecDepth 26000', '']


@cache
def ordered(j):
    # The list is checked against PicksA ... PicksE by the kernel.
    parts = [(n, s, t) for n, r, _, s, t, *_ in frames() if j == r]
    if j >= 0:
        parts += [(None, s, t) for r, C, s, t, i, b, X, Y, w in centers_list()
                  if r == j and w == 2 and (not X or not Y)]
    return parts


def kind(j):
    return 8 if j < 0 else 6


def sides(j):
    return [0] if j < 0 else [0, 1]


def tile(j):
    return next(C for n, r, C, *_ in frames() if r == j)


def normalize(C, s, f):
    return tuple(sorted(transform(set(C)-port(*s), *s, O, 0, f)))


def inverse(s, f):
    p, = transform([O], *s, O, 0, f)
    return p, (s[1] if f else -s[1]) % 6, f


def tip(j, r, d):
    return 'Inner'+stem(j)+'p'+str(r)+'d'+str(d)


@cache
def test(j, r, d):
    k = kind(j)
    C = tile(j)
    n, a, b = ordered(j)[r]
    s, t = (b, a) if d else (a, b)
    rem = [p for p in C if p not in port(*t)]
    hits = []
    for i, X in enumerate(sets()[k]):
        Y = turn(X, t)
        h = bump(rem, Y)
        hits.append(h or [normalize(C+Y, s, f) for f in (False, True)])
    return n, s, t, hits


@cache
def data(k):
    owners = {}
    for j in (range(5) if k == 6 else [-1]):
        for r in range(len(ordered(j))):
            for d in sides(j):
                n, s, t, hits = test(j, r, d)
                for i, Y in enumerate(hits):
                    if isinstance(Y, str):
                        continue
                    for f, v in enumerate(Y):
                        if n is None:
                            owners.setdefault(v, None)
                        elif not owners.get(v):
                            owners[v] = (j, r, d, i, bool(f))
    B = sorted(owners)
    assert len(B) == (490 if k == 6 else 208)
    assert sum(v is None for v in owners.values()) == (26 if k == 6 else 0)
    assert all(len(x) == 42 for x in B)
    return B, {x: i for i, x in enumerate(B)}, owners


def ranges(k):
    return range(0, len(data(k)[0]), WIDTH)


def block(k, p):
    return name(k)+'b'+str(p)


def at(k, r):
    return name(k)+'.x'+str(r)


def body(k):
    B = data(k)[0]
    ns = []
    for p in ranges(k):
        n = block(k, p)
        ns.append(n)
        out = start('TailCheck')+['namespace '+name(k), '']
        ids = list(range(p, min(p+WIDTH, len(B))))
        out += [f'def x{i} : List Pt := {points(B[i])}' for i in ids]
        out += ['', f'def part{p} : Stock := '+arr(f'x{i}' for i in ids), '', 'end '+name(k)]
        emit(n, out)
    out = start(*ns)+['namespace '+name(k), '',
          'def stock : Stock := '+' ++ '.join(f'part{p}' for p in ranges(k)), '', 'end '+name(k)]
    emit(name(k), out)


def direction(j, r, d):
    k = kind(j)
    n, s, t, hits = test(j, r, d)
    W = addmod(k)
    H = base(j)
    K = tip(j, r, d)
    _, index, owners = data(k)
    entries = [tag if isinstance(tag, str) else f'.keep {index[tag[0]]} {index[tag[1]]}'
               for tag in hits]
    S = name(k)+'.stock'
    G, F = [pose((*s, f)) for f in (False, True)]
    deps = ['ProofBody12', name(k), 'Vault'+stem(j), 'Tails6' if k == 6 else 'TailsP8']
    # Bound the peak size of a single kernel reduction, also on the two
    # hub sockets where 52 placements of the terminal tile fit at once.
    pieces = []
    out = []
    cuts = [i for i,h in enumerate(entries) if h.startswith('.keep')][9::9]+[len(entries)]
    prev = 0
    for stop in cuts:
        nm = f'{K}_part{prev}'
        pieces.append(nm)
        tag = arr(f'{W}row{i}' for i in range(prev,stop))
        out += [f'private theorem {nm} : PathFringe {H} {seat(s)} {seat(t)} {S} {tag} :=',
                f'  on_fringe {G} {F}', f'    {arr(entries[prev:stop])} (by decide +kernel)', '']
        prev = stop
    term = pieces[0]
    for nm in pieces[1:]:
        term = f'({term}.append {nm})'
    out += [f'theorem {K}_cover : PathFringe {H} {seat(s)} {seat(t)} {S} {W} :=', '  '+term]
    emit(K, start(*deps)+out)
    if n is None:
        return
    prices = []
    arms = set()
    for i, Y in enumerate(hits):
        if isinstance(Y, str):
            continue
        for f, v in enumerate(Y):
            if owners[v] != (j, r, d, i, bool(f)):
                continue
            a = index[v]
            g = inverse(s, bool(f))
            assert map_S(tile(j)+turn(sets()[k][i], t), g) == set(v) | front
            assert map_S(port(*s), g) == front
            arms.add(mod(k, i))
            z = f'Vault{stem(j)}.center{n}'+('.reverse' if d else '')
            prices += [f'theorem {at(k,a)}_cost : BodyCost {at(k,a)} 5 := by',
                  f'  refine BodyCost.assemble (H:={H}) (s:={seat(s)}) (t:={seat(t)}) (Y:={W}row{i})',
                  f'    {z} Arm{k}x{i}.ready ?_ {pose(g)} ?_ ?_ ?_', '  all_goals decide +kernel', '']
    if k == 6:
        deps[0] = 'RoomBits'
        prices = [line.replace('.ready ?_', '.ready (disjoint_by_bits ?_)') for line in prices]
    if prices and len(prices) <= 5*28:
        emit(K+'Cost', start(*deps, *sorted(arms))+prices)
    elif prices:
        parts = []
        assert len(prices) % 5 == 0
        for b0 in range(0, len(prices), 5*18):
            part = K+'Pin'+str(b0//5)
            parts.append(part)
            emit(part, start(*deps, *sorted(arms))+prices[b0:b0+5*18])
        emit(K+'Cost', start(*parts))


def bundle(j):
    k = kind(j)
    pairs = ordered(j)
    keys = [tip(j, r, d) for r in range(len(pairs)) for d in sides(j)]
    S = name(k)+'.stock'
    out = start('FarMenu', *keys)
    if k == 8:
        out += ['theorem inner8_cover (s : Seat) (e : s=postB ∨ s=postC) :',
                f'    PathFringe hubCells postA s {S} addP8 := by',
                '  rcases e with rfl|rfl']+[f'  · exact {n}_cover' for n in keys]
    else:
        out += [f'theorem inner{stem(j)}_cover : PortPairs {base(j)} Picks{stem(j)}.pairs {S} := by',
                '  intro x h', f'  simp only [Picks{stem(j)}.pairs,List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+'|'.join(['rfl']*len(pairs))]
        out += [f'  · exact ⟨{tip(j,r,0)}_cover,{tip(j,r,1)}_cover⟩' for r in range(len(pairs))]
    emit('AllInner'+stem(j), out)


def main():
    for k in (6, 8):
        body(k)
    for j in [-1, 0, 1, 2, 3, 4]:
        for r in range(len(ordered(j))):
            for d in sides(j):
                direction(j, r, d)
        bundle(j)


if __name__ == '__main__':
    check(main)
