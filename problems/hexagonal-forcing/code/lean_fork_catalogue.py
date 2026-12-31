"""From the three sockets to an irredundant catalogue of all trivalent forks.
The Lean kernel checks each rejected pair against a concrete adjacent pair
of cells and counts all accepted triples without a hash of a completed shape.
"""
from functools import cache
from lean_fork_fees import fee
from lean_fork_tables import menu, trio, options, tile
from lean_fork_shelves import short, long, save, check, start, mask, closed, arr
from lean_joint_frames import token


def write(n, out):
    save('lean_fork_catalogue', n, out)


def survey(j):
    n = f'ForkTurns{j}'
    a = chr(65+j)
    S = menu(j)
    H = tile(j)
    out = start('ThreeStamp', S)
    out += [f'namespace {n}', f'open Picks{a} {S}', '',
            f'theorem base : Optimal {H}.toFinset 3 :=',
            '  catalogue3.2.1 _ (by simp [bests3])', '',
            f'theorem turns : AllTurns {H} poses := by',
            '  apply all_turns (by decide +kernel)', '  unfold Survey', '  decide +kernel', '',
            'theorem split : used.Pairwise (Split3 poses) := by',
            '  unfold Split3', '  decide +kernel', '',
            'end '+n]
    write(n, out)


@cache
def matrix(j, s, t, ordinary):
    l, X = (short if ordinary else long)(j, s)
    r, Y = short(j, t)
    n = f"Fork{'SS' if ordinary else 'LS'}{j}p{s}{t}"
    out = start('ThreeCatalog', l, r)
    halo = [int(mask(closed(y)), 16) for y in Y]
    trace, choices = [], []
    for x in X:
        b = int(mask(x), 16)
        row, good = [], []
        for y, m in zip(Y, halo):
            if b & m:
                assert not set(x).isdisjoint(closed(y))
                row.append(token(x, y))
            else:
                row.append('(0,0)')
            good.append(not (b & m))
        trace.append(arr(row))
        choices.append(good)
    out += [f'namespace {n}', 'def collisions : List (List (ℕ × ℕ)) := [',
            '  '+',\n  '.join(trace)+']', '',
            f'theorem exact : ClearAll {l}.panes {r}.panes := by',
            '  apply ClearAll.checked (C:=collisions)', '  decide +kernel', '',
            'end '+n]
    write(n, out)
    return n, choices


def group(j, r):
    t, x, y = r
    l, X = long(j, t)
    p, Y = short(j, x)
    q, Z = short(j, y)
    u, A = matrix(j, t, x, False)
    v, B = matrix(j, t, y, False)
    w, C = matrix(j, x, y, True)
    count = sum(a and b and c for ax, bx in zip(A, B)
                for a, row in zip(ax, C) for b, c in zip(bx, row))
    assert count > 0
    name = f'ForkBatch{j}p{t}{x}{y}'
    survey = f'ForkTurns{j}'
    pay = fee(j, r)
    H = tile(j)
    out = start(u, v, w, pay, survey)
    out += [f'namespace {name}', f'open Picks{chr(65+j)}', '',
            'def seats : Trio := '+trio(j, r),
            f'def pack : Group3 := ⟨seats,layouts3 {H} {l}.panes {p}.panes {q}.panes,{count}⟩', '',
            f'theorem board : ThreeSheet {H} seats {l}.panes {p}.panes {q}.panes :=',
            f'  ⟨{survey}.base,{pay}.price,{pay}.first,{pay}.second,{pay}.third,',
            f'    {l}.shelf,{p}.shelf,{q}.shelf⟩', '',
            f'theorem verified : Correct3 {H} pack := by',
            f'  refine board.certify {survey}.turns ?_ {u}.exact {v}.exact {w}.exact ?_',
            '  · unfold TrioTest; decide +kernel',
            '  decide +kernel', '',
            'end '+name]
    write(name, out)
    return name, count


def collect(j):
    survey(j)
    V = [group(j, r) for r in options(j)]
    n = f'ForkSum{j}'
    H = tile(j)
    total = sum(x for _, x in V)
    S = menu(j)
    out = start('Fold3', *[v for v, _ in V])
    out += [f'namespace {n}', 'def groups : List Group3 := '+arr(v+'.pack' for v, _ in V),
            f'def book := bind3 {H} {S}.used groups {total}', '',
            'theorem verified : Exact3 book := by',
            f'  refine bind3_exact (by simp [bests3]) ForkTurns{j}.turns ?_ rfl ForkTurns{j}.split rfl',
            '  intro p h', '  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at h',
            '  rcases h with '+'|'.join(['rfl']*len(V))]
    out += [f'  · exact {v}.verified' for v, _ in V]+['', 'end '+n]
    write(n, out)
    print(j, total, [x for _, x in V])
    return total


def main():
    assert sum(collect(j) for j in (0, 1, 3)) == 32110


if __name__ == '__main__':
    check(main)
