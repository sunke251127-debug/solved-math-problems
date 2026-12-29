"""All possible ordered long and unordered short seats of a six-port fork.
The computation suggests representatives. Lean rechecks exhaustiveness, the
witnesses for excluded cases, and each use of a lattice isometry.
"""
from itertools import combinations
from functools import cache
from lean_wide_caps import info, rawports, tables, states, port
from lean_centre12 import header, seat, save, check, arr
from lean_catalogue8 import transforms, match


def grid(j):
    return info(j)[0], [s for s, *_ in rawports(j)]


def triples(j):
    C, S = grid(j)
    P = tables(C)[2][0]
    H = [next(a for a in P.terminals if P.inter[a] == port(*s)) for s in S]
    A = list(states(P))
    for t, r in enumerate(H):
        for x, y in combinations([i for i in range(len(S)) if i != t], 2):
            inv = (1 << r) | (1 << H[x]) | (1 << H[y])
            if all((z & ~inv).bit_count()+int(bool(f >> r & 1) == (r in P.sources)) >= 2
                   for f, z in A):
                assert S[x][1] % 2 != S[y][1] % 2
                yield (t, x, y)


@cache
def reduced(j):
    if j == 4:
        return []
    C, S = grid(j)
    P = []
    for g in transforms(C, set(C)):
        p = []
        for s in S:
            v, = [i for i, b in enumerate(S) if match(s, b, g)]
            p.append(v)
        P.append(p)
    out = []
    for t, x, y in triples(j):
        candidates = [(p[t], *sorted([p[x], p[y]])) for p in P]
        if min(candidates) == (t, x, y):
            assert candidates.count((t, x, y)) == 1
            out.append((t, x, y))
    return out


def options(j):
    return [r for r in reduced(j) if j != 0 or not set(r) & {2, 4}]


def trio(j, r):
    C, S = grid(j)
    return '('+','.join(seat(S[i]) for i in r)+')'


def tile(j):
    return 'other3_0' if j == 4 else f'best3_{j}'


def menu(j):
    return 'ForkTable'+chr(65+j)


def table(j):
    a = chr(65+j)
    n = menu(j)
    base = tile(j)
    live = options(j)
    extra = [r for r in reduced(j) if r not in live]
    out = header('ForkMenu', 'Picks'+a)
    out += ['set_option maxHeartbeats 85000000', 'set_option maxRecDepth 32000',
            'open Charge World', f'namespace {n}', f'open Mid3{a} Picks{a}', '',
            'def used : List Trio := '+arr(trio(j, r) for r in live),
            'def spare : List Trio := '+arr(trio(j, r) for r in extra), '']
    title = f'theorem screen : TriScreen {base} tags posts pick (used++spare) poses := by'
    if j in (1, 2, 3, 4):
        start = 'ForkSet'+a
        save('lean_fork_tables', start, out+['end '+n])
        parts = []
        for i in range(6):
            part = 'ForkTry'+a+str(i)
            parts.append(part)
            piece = header(start)+['set_option maxHeartbeats 45000000',
                     'open Charge World', f'namespace {n}', f'open Mid3{a} Picks{a}', '',
                     f'theorem row{i} : ∀ x ∈ posts, ∀ y ∈ posts,',
                     f'    ¬FreeTriple 2 tags posts[{i}] x y ∨',
                     f'      TriRoute {base} (pick posts[{i}].1) (pick x.1) (pick y.1)',
                     '        (used++spare) poses := by',
                     '  unfold FreeTriple FreePair TriRoute', '  decide +kernel', '', 'end '+n]
            save('lean_fork_tables', part, piece)
        out = header(*parts)+['open Charge World', f'namespace {n}', f'open Mid3{a} Picks{a}', '',
               title, '  intro z h',
               '  simp only [posts,List.mem_cons,List.not_mem_nil,or_false] at h',
               '  rcases h with rfl|rfl|rfl|rfl|rfl|rfl']
        out += [f'  · exact row{i}' for i in range(6)]+['']
    else:
        out += [title, '  unfold TriScreen FreeTriple FreePair TriRoute', '  decide +kernel', '']
    out += [f'theorem include_all {{Z : Stock}} (b : ∀ v ∈ used, TriJoin Z {base} v) :',
            f'    CoversTrio {base} tags posts pick Z := by',
            '  apply cover_trios screen', '  intro v h',
            '  rcases List.mem_append.mp h with i|i', '  · exact b _ i']
    if extra:
        out += ['  simp only [spare,List.mem_cons,List.not_mem_nil,or_false] at i',
                '  rcases i with '+'|'.join(['rfl']*len(extra))]
        for t, x, y in extra:
            if x == 2:
                out += ['  · exact TriJoin.first_blocked denied4']
            else:
                assert y == 4
                out += ['  · exact TriJoin.last_blocked denied11']
    else:
        out += ['  exact (List.not_mem_nil i).elim']
    out += ['', 'end '+n]
    save('lean_fork_tables', n, out)


def main():
    for j in range(5):
        table(j)
    assert [len(options(j)) for j in range(5)] == [2, 16, 0, 6, 0]
    print('Three-seat reductions', [len(reduced(j)) for j in range(5)])


if __name__ == '__main__':
    check(main)
