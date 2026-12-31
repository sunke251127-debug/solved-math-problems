"""Extend the two long bodies of a path across every four-cell room.
The certificate for each room is shared by all the admitted branches.
"""
from lean_offset_bodies import (cache, data, ranges, block, WIDTH, name, at, tip,
                                start, save, check, points, arr, turn, bump, O, front, rooms)
from lean_wide_caps import info, port
from terminal import closed


def emit(n, lines):
    save('lean_offset_rooms', n, lines)


def prefix(k):
    return 'OuterPath'+str(k)


def part(k, p):
    return prefix(k)+'b'+str(p)


def flats(k, p):
    return prefix(k)+'.part'+str(p)


def row(k, p, i):
    return prefix(k)+'.y'+str(p)+'a'+str(i)


def entries(k, p):
    B = data(k)[0]
    for h, (T, s) in enumerate(rooms()):
        for i, X in enumerate(B[p:p+WIDTH], p):
            Y = turn(X, s)
            tag = bump([v for v in Y if v != s[0]], [O]+T)
            Z = Y+[v for v in T if v not in front]
            if tag is None:
                assert len(set(Z)) == len(Z) == 44
                assert O not in closed(Z)
            yield h, i, tag, Z


@cache
def board(k, p):
    L = []
    K = [[] for _ in rooms()]
    for h, i, tag, Z in entries(k, p):
        if not tag:
            tag = f'.save {len(L)}'
            L.append((h, i, Z))
        K[h].append(tag)
    return L, K


def sectors():
    for j in (0, 1, 3):
        for t in (range(3) if j == 1 else [0]):
            yield j, t


@cache
def admission(k, p, j, t):
    C, S = info(j)
    s = S[t]
    rem = [v for v in C if v not in port(*s)]
    hit = []
    placed = []
    for m, (_, _, X) in enumerate(board(k, p)[0]):
        Y = turn(X, s)
        tag = bump(rem, Y)
        if tag is None:
            tag = f'.save {len(placed)}'
            placed.append((m, Y))
        hit.append(tag)
    return placed, hit


@cache
def needed(k, p):
    return sorted({m for j, t in sectors() for m, _ in admission(k, p, j, t)[0]})


def outer(k, p):
    L, K = board(k, p)
    n = part(k, p)
    H = prefix(k)
    out = start('ProofBody12', block(k, p))
    out += [f'def {row(k,p,m)} : List Pt := {points(Z)}' for m, (_, _, Z) in enumerate(L)]
    out += ['', f'def {flats(k,p)} : Stock := '+arr(row(k,p,m) for m in range(len(L))),
            '', f'def {H}.marks{p} : List (List Mark) := [', '  '+',\n  '.join(map(arr,K))+']', '',
            f'theorem {H}.check{p} : TailList {name(k)}.part{p} {flats(k,p)} :=',
            f'  tails_of_review (K:={H}.marks{p}) (by decide +kernel)']
    emit(n, out)


@cache
def authors(k, p):
    B, _, owners = data(k)
    L = board(k, p)[0]
    return {m: tip(*owners[B[L[m][1]]][:3])+'Cost' for m in needed(k, p)}


def priced(k, p):
    L = board(k, p)[0]
    n = part(k, p)
    req = authors(k, p)
    out = start(n, 'RoomBits', 'UnitLinks', *sorted(set(req.values())))
    for m in needed(k,p):
        h, i, _ = L[m]
        y = row(k,p,m)
        out += [f'theorem {y}_credit : BranchCredit basePair.toFinset {y}.toFinset true 5 :=',
                f'  {at(k,i)}_cost.install UnitLink{h}.valid (by decide +kernel) (by decide +kernel)','']
    if req:
        emit(n+'Cost', out)


def all_tails(k):
    H = prefix(k)
    out = start(name(k), *[part(k,p) for p in ranges(k)])
    out += [f'def {H}.stock : Stock := '+' ++ '.join(flats(k,p) for p in ranges(k)),
            '', f'theorem {H}.checked : TailList {name(k)}.stock {H}.stock :=']
    pr = f'{H}.check0'
    for p in list(ranges(k))[1:]:
        pr = f'({pr}.merge {H}.check{p})'
    out += ['  '+pr]
    emit(H, out)


def main():
    for k in (6, 8):
        total = count = 0
        for p in ranges(k):
            outer(k, p)
            priced(k, p)
            total += len(board(k,p)[0])
            count += len(needed(k,p))
        all_tails(k)
        print(k, total, count)
        assert (total, count) == ((2396, 562) if k == 6 else (1152, 364))


if __name__ == '__main__':
    check(main)
