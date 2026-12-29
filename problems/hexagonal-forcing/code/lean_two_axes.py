"""Regenerate the five small centers and the two 22-cell connectors.

Each small center has four marked terminal pairs. A conditional proof uses
only four cases by pairing opposite charges. With a 22-cell connector the
same center supplies the four-ports-held bound. All arithmetic is integral.
"""
import argparse
import json
from itertools import product

from lean_threefold import (DATA, archives, symmetries, mesh, socket, floor,
                            seat, port, FOLDER, points, pins)
from lean_mirror_stop import beams
from lean_trines import grid
from nine_frames import extend_rooms, turn

RESET = [True, False, False, True]


def centers():
    # Rotate the last positive-defect four-terminal patch. Its area is 14.
    source = grid(4)[5]
    yield 2, 2, 3, sorted((6-y, x+y-7) for x, y in source)
    for k in range(3, 7):
        candidates = [X for _, _, X in archives(k)
                      if len({x for x, y in X}) == 5
                      and symmetries(X)[0] == [0, 3]
                      and len(symmetries(X)[1]) == 2]
        X, = candidates
        yield k, 3*k-6, 3*k-6, sorted(X)


def seats(y, z):
    return [((3, y), 0), ((1, y+1), 1), ((1, z-y), 3), ((3, z-y-1), 4)]


def save(name, out, write, extra=None):
    path = FOLDER/'twelve'/((extra or name)+'.lean')
    body = '\n'.join(out+['end '+name, '', 'end Hex.Honey.Grow', ''])
    body = body.replace('code/lean_five.py', 'code/lean_two_axes.py')
    if write:
        path.write_text(body, encoding='utf8', newline='\n')
    assert path.read_text(encoding='utf8') == body, path


def payments(out, view, ids, k):
    n = view[0].n
    full = (1 << n)-1
    z = full ^ sum(1 << i for i in ids)
    pairs = [(0, 1), (3, 2)]
    choices = []
    for bits in product([0, 1], repeat=2):
        taken = [(r, j, ids[j]) for r, pair in enumerate(pairs)
                 if bits[r] for j in pair]
        a = full ^ sum(1 << i for r, j, i in taken)
        h = k-2+sum(bits)
        key = 'due'+''.join(map(str, bits))
        choices.append((a, h, key, taken))
        floor(out, view, key, h, (a, z))
        out += [f'theorem check{key} : Floor order {a} {z} {h} {key}=true := by decide +kernel', '']
    bill = '0'
    for b, i in reversed(list(zip(RESET, ids))):
        bill = f'lost (g {i}) {str(b).lower()}+({bill})'
    out += [f'def costs (g : Fin {n} → Bool) : ℕ := '+bill, '',
            'private theorem active {a b : Bool} (e : (a && !b)=true) : a=true ∧ b=false := by',
            '  cases a <;> cases b <;> simp at *', '',
            f'theorem payment : MixedFloors order {z} (fun g => {k}-costs g) := by',
            '  intro g', f'  have bound := paired_bill {k} (by decide) '+' '.join(f'(g {i})' for i in ids)]

    def descend(level, mask, pad):
        if level < 2:
            i, j = [ids[v] for v in pairs[level]]
            out.append(pad+f'cases b{level} : (g {i} && !g {j}) with')
            for bit in (0, 1):
                out.append(pad+('| true =>' if bit else '| false =>'))
                descend(level+1, 2*mask+bit, pad+'  ')
            return
        a, h, key, taken = choices[mask]
        out.append(pad+'rw [b0,b1] at bound')
        out.append(pad+f'refine ⟨{a},{h},{key},?_,check{key},bound⟩')
        out.append(pad+'intro v w')
        cond = ' ∨ '.join(f'v={i}' for r, j, i in taken) or 'False'
        out.append(pad+f'have m : {cond} :=')
        out.append(pad+f'  (by decide +kernel : ∀ v : Fin {n}, v ∉ decode {n} {a} → {cond}) v w')
        if taken:
            out.append(pad+'rcases m with '+'|'.join('rfl' for _ in taken))
            for r, j, _ in taken:
                b = str(not RESET[j]).lower()
                field = 1 if RESET[j] else 2
                out.append(pad+f'· exact ⟨{b},by unfold simple;decide +kernel,(active b{r}).{field}⟩')
        else:
            out.append(pad+'exact m.elim')
    descend(0, 0, '  ')
    out.append('')
    if k in (3, 4):
        out += [f'theorem plain : MixedFloors order {z} (fun _ => {k-2}) := by',
                f'  refine fun _ => ⟨{full},{k-2},due00,?_,checkdue00,le_rfl⟩',
                f'  intro i w', f'  exact (w ((by decide +kernel : ∀ v : Fin {n}, v ∈ decode {n} {full}) i)).elim', '']
    return z


def make_center(k, y, z, A, write):
    name = 'BoxBase'+str(k)
    out, view, _ = mesh(name, A)
    out = ['import SteadyBill', 'import BoxExtra']+out
    out += ['open FourArms QuotientData', '']
    graph, order, up, down = view
    a, b = 2-min(x for x, y in A), 2-min(y for x, y in A)
    ids = []
    for j, s in enumerate(seats(y, z)):
        places = {(x+a, y+b) for x, y in port(*s)}
        i, = [order.index(i) for i in graph.terminals if places <= graph.inter[i]]
        ids.append(i)
        assert bool(up[i]) != RESET[j]
        socket(out, j, s, i)
    if k >= 3:
        floor(out, view, 'closed', k)
        out += [f'theorem sharp : Optimal cells.toFinset {k} := by',
                '  apply table.optimal_floor (V\':=closed) (by decide)',
                f'  · rw [(main_result.2.2 {k} (by decide)).1]',
                '    decide +kernel', '  decide +kernel', '']
    mask = payments(out, view, ids, k)
    ports = ','.join(f'((Seat.cap {seat(s)}).toFinset,{str(b).lower()})'
                     for s, b in zip(seats(y, z), RESET))
    out += [f'def basis : List Opening := [{ports}]', '',
            'theorem separate : basis.Pairwise (fun p q => Apart p.1 q.1) := by',
            '  unfold basis Apart', '  decide +kernel', '',
            f'theorem sheet : PortSheet mesh cells {mask} basis costs := by']
    for j in reversed(range(4)):
        tail = 'PortSheet.nil' if j == 3 else f'w{j+1}'
        out += [f'  have w{j} := table.enter (z:={mask}) socket{j} {str(RESET[j]).lower()} (by decide +kernel)',
                '    (by unfold simple;decide +kernel) (by decide +kernel) '+tail]
    out += ['  exact w0', '',
            f'theorem axes : symmetric {z} cells.toFinset := by',
            '  constructor <;> decide +kernel', '',
            f'theorem center : SimpleCenter cells.toFinset {k} {y} {z} := by',
            '  refine ⟨?_,axes,by decide,by decide +kernel⟩',
            f'  have m := table.settle (k:={k}) (count:={len(A)}) sheet payment separate (by decide +kernel)',
            f'  rwa [show basis=four {z} (FourArms.socket 3 {y}) by decide +kernel] at m', '']
    if k >= 3:
        out += [f'theorem all (n : ℕ) : FourArms.Attained ({k}+16*n) := by',
                '  by_cases p : n=0',
                '  · subst n', '    exact ⟨_,sharp,axes.axes⟩',
                '  exact center.long (by omega) (by decide)', '']
    if k in (3, 4):
        out += [f'theorem first : SocketCenter cells.toFinset {k} {z} := by',
                '  refine ⟨?_,axes,center.line⟩',
                f'  have m := table.steady (k:={k-2}) (count:={len(A)}) sheet plain separate (by decide +kernel)',
                f'  rwa [show basis=four {z} (FourArms.socket 3 {z}) by decide +kernel] at m', '']
    save(name, out, write)


def connector(name, z, X, imports, regular):
    """Build one 22-cell connector. Only a four-arm centre needs the angular sector bound."""
    s, t = ((3, z), 0), ((10, z), 0)
    assert len(X) == 22 and not set(X) & port(*s) and port(*t) <= set(X)
    out, view, label = mesh(name, set(X) | port(*s))
    out = ['import '+dep for dep in imports+['ConnectorFloor', 'LimbCert']]+out
    out += ['open FourArms', '']
    i, j = label(s), label(t)
    full = (1 << view[0].n)-1
    fs = full ^ (1 << i)
    floor(out, view, 'standalone', 3, (full, full))
    floor(out, view, 'suppressed', 3, (fs, fs))
    out += [f'def side : List Pt := {points(X)}', '',
            f'theorem starter : Limb (FourArms.socket 3 {z}) side.toFinset true 3 := by',
            f'  have w := mesh.limb_check (k:=3) (S:=Seat.cap {seat(s)}) (X:=side)',
            f'    {i} false order nextStep standalone suppressed cells (by decide) table.layout',
            '    shell table.good table.law table.paths (by unfold simple;decide +kernel)',
            '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
            f'  rw [show (Seat.cap {seat(s)}).toFinset=FourArms.socket 3 {z} by decide +kernel] at w',
            '  exact w', '']
    socket(out, 0, t, j)
    mask = pins(out, view, (j, i), 3)
    need = ('Side', 'FourArms.sector') if regular else ('Toe', 'Reach RangeProof.Bounds RangeProof.Ends')
    out += [f'theorem ready : {need[0]} side.toFinset {z} := by',
            f'  refine ⟨starter,?_,by decide +kernel,by unfold {need[1]};decide +kernel,by decide +kernel⟩',
            f'  rw [show FourArms.socket 10 {z}=(Seat.cap {seat(t)}).toFinset by decide +kernel]',
            f'  refine table.connector (i:={i}) (z:={mask}) socket0 (by decide +kernel)',
            '    (by decide +kernel) (by decide +kernel) ?_ ?_ (by unfold simple;decide +kernel)',
            '    (by unfold simple;decide +kernel) (by decide) (by decide) (by decide) ?_ payment',
            '  · unfold Apart', '    decide +kernel',
            f'  · have h : ∀ p ∈ FourArms.socket 3 {z}, ∀ d : I, mesh.block (corner p d)={i} := by decide +kernel',
            '    intro v a', '    obtain ⟨p,b,c⟩ := mem_verts.mp a',
            '    obtain ⟨q,rfl⟩ := mem_corners.mp c', '    exact h p b q',
            f'  exact ⟨corner (3,{z+1}) 0,by decide +kernel⟩', '']
    return out


def make_side(k, z, X, write):
    name = 'BoxSide'+str(k)
    center = 'BoxBase'+str(k)
    out = connector(name, z, X, [center], True)
    out += [f'theorem all (n : ℕ) : FourArms.Attained ({k}+10+16*n) := by',
            f'  apply {center}.first.extend (by decide) (by decide) ready _ n',
            '  unfold Apart', '  decide +kernel', '']
    save(name, out, write)


def generate(write):
    data = {}
    wings, _ = extend_rooms(beams())
    for k, y, z, A in centers():
        make_center(k, y, z, A, write)
        data[str(k)] = dict(y=y, z=z, cells=A)
        if k in (3, 4):
            X = sorted((4-x, z-y) for x, y in turn(wings[132], ((1, 0), 3)))
            make_side(k, z, X, write)
            data[str(k)]['side'] = X
    path = DATA/'two_axes.json'
    body = json.dumps(data, separators=(',', ':'))+'\n'
    if write:
        path.write_text(body, encoding='ascii', newline='\n')
    assert path.read_text(encoding='ascii') == body
    print('Verified 5 centers, 2 connectors, and 4 charged ports at each center')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    generate(p.parse_args().write)
