"""Lean certificates for a common three-outlet tile. Run under Python 3.11+."""
from pathlib import Path
import sys
import argparse
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent/'code'))
from lean_radial import file, rows, OUTPUT
from lean_pivots import geometry
from lean_junctions import nodes, row, points
from five_arms import V, S, O, plus, phi, block, action
from comb import LOW, HIGH

PORTS = [(V, 0, False), LOW, HIGH]


def neg(t):
    return (-t[0], -t[1])


def branching():
    X = {neg(x) for x in S}
    C = {(0, 0), (0, 1)}
    _, view, sx, sy = geometry('RepeatTile', C|X)
    P, o, up, dn = view

    def label(p):
        return o.index(block(P, plus(neg(p), (sx, sy))))

    i = label(O)
    assert not up[i]
    bits = []
    text = 'namespace Twig\nopen RepeatTile\n'
    checks = ''
    for n, g in enumerate(PORTS):
        p, t, f = g
        j = label(p)
        h = o[j]
        U, D = (P.up, P.down) if h in P.sources else (P.down, P.up)
        w, = [v for v in U[h] if not D[v]&U[h]]
        assert (not up[j]) == (t%2 == 0)
        bits.append(j)
        text += f'def g{n} : Pose := ⟨{neg(p)},{t},{str(f).lower()}⟩\n'
        text += f'def a{n} : Gate {P.n} := ⟨outlet g{n},{j},{o.index(w)}⟩\n'
        q = neg(phi((0, -1), g))
        checks += f"""
theorem sock{n} : mesh.Socket a{n}.plug.area a{n}.mark := by
  apply domino data_ok.layout (p:={neg(p)}) (q:={q})
  · unfold Adj
    decide +kernel
  all_goals decide +kernel
"""
    a = (1<<P.n)-1-sum(1<<j for j in bits)
    z = a^(1<<i)
    bins, dag = nodes(*view, start=(a, z))
    assert next(j for j, c in enumerate(bins) if c) == 4
    text += 'def arms : List Pose := [g0,g1,g2]\n'
    text += f'def gates : List (Gate {P.n}) := [a0,a1,a2]\n'
    text += rows('traceRows', P.n, dag)
    text += f"""
theorem bill : Floor order {a} {z} 4 traceRows=true := by
  apply assembled (X:=traceRows) (p:={row(dag[0])}) (Y:=traceRows.tail)
  · decide +kernel
  · rfl
  decide +kernel
"""
    text += checks+f"""
theorem rack : Rack socket tile (arms.map outlet) 4 := by
  change Rack socket tile (gates.map Gate.plug) 4
  apply build_rack data_ok bill (i:={i})
  · intro x e
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    all_goals
      constructor
      · unfold simple
        decide +kernel
      · decide +kernel
      · unfold Frontier.dir Matrix.rel Matrix.strict
        decide +kernel
      · unfold Frontier.dir Matrix.rel Matrix.strict
        decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x e
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · exact sock0
    · exact sock1
    · exact sock2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold simple
    decide +kernel
  · decide +kernel

theorem ports : arms.Pairwise (fun g h => Apart (outlet g).area (outlet h).area) := by
  unfold Apart Adj
  decide +kernel

end Twig
"""
    file('TwigTile', 'TwigCheck', text)


def cuts():
    from collections import defaultdict
    from side_index import sides
    from lean_harbor_map import place
    from lean_junctions import connected
    sites = [O]+[neg(v[0]) for v in PORTS]
    X = {neg(a) for a in S}
    piece = X|{O}
    halo = X|{O, (0, 1)}
    D = defaultdict(dict)
    for _, Y, p, U in sides(halo):
        if O not in Y:
            D[Y][p] = U & piece

    def stats(row):
        p, U = row
        return (len(U), tuple(i for i, v in enumerate(sites) if v in U))

    def mask(Y):
        return tuple(sorted(map(stats, D[Y].items()), reverse=True))

    def ticket(Y):
        a, b = place(Y, set(D[Y]))
        codes = (f'({p},{points(connected(U))})'
                 for p, U in sorted(D[Y].items(), key=stats, reverse=True))
        return f'⟨{a},{b},['+','.join(codes)+']⟩'

    def strip(m, flags):
        return f'({m},['+','.join(str(i in flags).lower() for i in range(4))+'])'

    rooms = sorted(D, key=lambda Y: (mask(Y), sorted(Y)))
    tickets = ',\n  '.join(map(ticket, rooms))
    stencils = ',\n  '.join('['+','.join(strip(*r) for r in mask(Y))+']' for Y in rooms)
    assert list(map(mask, rooms)) == [((2, ()),)]*4+[
        ((2, (j,)),) for j in range(1, 4)]+[((24, (1, 2, 3)), (16, (0,)))]
    text = """
open Harbors Grow.Rooms
namespace Twig

def cards : List Ticket := [
  TICKETS]

theorem ready : ∀ r ∈ cards, r.Valid piece ∧ r.room.Nonempty ∧ (0 : Pt) ∉ r.room := by
  intro r h
  simp only [cards,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def stencils : List Stencil := [
  STENCILS]

theorem stamps : cards.map (printOf [0,tip g0,tip g1,tip g2])=stencils := by decide +kernel

def weights (a b c : ℕ) : Loads := [(tip g0,a),(tip g1,b),(tip g2,c)]

theorem read_piece (m a b c : ℕ) (t : Gauge) :
    bank piece 0 ((0,m)::weights a b c) t =
      4*t {2}+t {2+a}+t {2+b}+t {2+c}+t {24+(a+(b+c)),16+m} := by
  rw [piece_stencil ready rfl (by decide +kernel) stamps rfl (V:=[m,a,b,c]) rfl,stencils,estimate]
  simp only [readAt,totalAt,tap,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    if_true,Bool.false_eq_true,if_false,zero_add,add_zero]
  rw [show 4*t {2}=t {2}+t {2}+t {2}+t {2} by omega]
  simp only [add_assoc]
  rfl

theorem kept : component (piece.erase (-2,0)) 0=([(0,0),(-1,0),(-2,1)] : List Pt).toFinset := by
  apply Closed.full
  all_goals decide +kernel

theorem off_seam (a b c : ℕ) :
    OnBoard (piece \\ component (piece.erase (-2,0)) 0) (weights a b c) := by
  rw [kept]
  intro u h
  simp only [weights,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  all_goals
    dsimp only
    decide +kernel

end Twig
""".replace('TICKETS', tickets).replace('STENCILS', stencils)
    file('TwigLedger', 'TwigPlate TwigTile', text)


def main(write=False):
    branching()
    cuts()
    base = HERE.parent/'formal' if HERE.name == 'code' else HERE/'formal'
    for name, text in OUTPUT.items():
        text = text.replace('by code/lean_radial.py', 'by radial/lean_twigs.py')
        text = text.replace('by radial/lean_radial.py', 'by radial/lean_twigs.py')
        p = base/(name+'.lean')
        if write and (not p.is_file() or p.read_text('utf8') != text):
            p.write_text(text, encoding='utf8', newline='\n')
        assert p.read_text('utf8') == text, name
    print('Checked', len(OUTPUT), 'modules for branching.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
