"""Five two-port physical modules, checked separately to avoid a product
of their state spaces. Coordinates place the incoming seam at zero."""
import argparse
from chain import unit
from lean_strings import FOLDER, fixedPM, phys, shift, shelling, tables, coord
from lean_spectra import nodes
from lean_special import board, rows, header, M, END
from collections import Counter
from state import states


def produce(p):
    S = shift(unit(p),(3,-1)) if p>2 else shift({(b,a) for a,b in unit(2)}, (3,0))
    assert max(S)==((5+3*(p-2),-2) if p>2 else (5,0))
    dx,dy = 2-min(x for x,y in S), 2-min(y for x,y in S)
    T = shelling(shift(S,(dx,dy)))
    matching = fixedPM(T, [(dx, dy), max(T)])
    sizes, F, (P, order, up, down) = tables(T, matching)
    i = order.index(P.block[phys((dx, dy), True)])
    o = order.index(P.block[phys(max(T), True)])
    poly, dag = nodes(P, order, up, down)

    def shuffle(mask):
        return sum(1<<j for j,x in enumerate(order) if mask>>x&1)

    tags = sorted((shuffle(a),shuffle(b)) for a,b in states(P))
    assert len(tags)==sum(poly)
    return sizes, F, (dx,dy), [(x-dx,y-dy) for x,y in T], poly, dag, tags, i, o


def polar_costs(p, tags, i, o):
    data = {(u,v):Counter() for u in range(3) for v in range(3)}
    for a,b in tags:
        def mode(j):
            return 2 if (a>>j&1) ^ (j==o if p==2 else j==i) else (b>>j&1)
        j,v = mode(i),mode(o)
        for u in range(3):
            if (u==2)==(j==2):
                data[u,v][(b&~((1<<i)|(1<<o))).bit_count()+int(u>0 and j>0)]+=1
    return {k: [d[j] for j in range(1+max(d,default=-1))] for k,d in data.items()}


def channels(p, sizes, F, delta, T, poly, dag, tags, i, o):
    s = header('WideRows','CutPair')+'\nnamespace Special\nopen Mode\n'
    cols = []
    derive = "connector" if p==2 else f"panel {p-3}"
    sign = "false true" if p==2 else "true false"
    for (u,v),cs in polar_costs(p, tags,i,o).items():
        name = 'weights'+str(u)+str(v)
        cols.append(name)
        s += f"""
theorem {name} : stepBins (Tag.cross {sign} first last) {M[u]} {M[v]} tags={cs} := by
  decide +kernel
"""
    s += f"""
theorem entries {{R : Type}} [CommSemiring R] (z : R) (u v : Mode) :
    channel tags.toFinset (Tag.cross {sign} first last) u v z= {derive} z u v := by
  rw [all_tags.read_step]
  cases u <;> cases v <;> simp only [{','.join(cols)},{derive.split()[0]},assess] <;> norm_num <;> ring
"""
    return s+END


def generate(p):
    data = produce(p)
    tag = f"Letter{p}"
    tip = max(data[3])
    def render(fn):
        return (fn(*data).replace("lean_special.py", "lean_letters.py")
                .replace("Special",tag).replace("WideMesh",tag+"Mesh")
                .replace("WideRows",tag+"Rows"))
    mesh = render(board)
    assert mesh.count("def tip : Pt := (16,-2)") == 1
    yield tag+"Mesh", mesh.replace("def tip : Pt := (16,-2)", "def tip : Pt := "+coord(tip))
    sign = "false true" if p==2 else "true false"
    rows_source = render(rows).replace("import "+tag+"Mesh", "import "+tag+"Mesh\nimport Oriented")
    yield tag+"Rows", rows_source.replace("Tag.checkTwo first", f"Tag.closed {sign} first")
    yield tag+"Step", render(lambda *args: channels(p,*args))
    print(p, len(data[3]), "cells", len(data[6]), "states", tip)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    for p in range(2,7):
        for n,s in generate(p):
            path = FOLDER/(n+".lean")
            if args.write:
                path.write_text(s,encoding="utf-8",newline="\n")
            if path.read_text(encoding="utf-8")!=s:
                raise ValueError(n)


if __name__=="__main__":
    main()
