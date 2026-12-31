"""Check the forty seven-cell neutral cores used for the eight-port test."""
from collections import Counter
from lean_mirror_ten import hand, precompute, points, ring, real_cells
from lean_five import onstock
from lean_centre12 import check, save
from lean_sixteen import header


def main():
    cores = precompute(7)[7]
    assert len(cores) == 40
    names = []
    hist = Counter()
    deps = ['ReflectEight', 'Growth7']+['Rings8Part'+str(j) for j in range(4)]
    out = [s.replace('lean_sixteen', 'lean_mirror_eight') for s in header(*deps)]
    for i, B in enumerate(cores):
        name = f'even_case_{i}'
        names.append(name)
        out += [f'theorem {name} : EvenCore {points(B)} := by']
        if hand(B):
            hist['core'] += 1
            out += ['  exact oct_blocked (by decide +kernel) (by decide +kernel)', '']
            continue
        out += ['  intro _', f'  refine ⟨_,_,_,checked8_{i},?_,?_,?_⟩']
        for r in (0, 2, 1):
            U = ring(B)[r::3]
            if sum(e % 2 for _, e in U) == 4:
                hist['even'] += 1
                out += ['  · exact fun _ _ _ => by decide +kernel']
            elif hand(real_cells(B, U)):
                hist['full'] += 1
                out += ['  · exact oct_row (by decide +kernel) (by decide +kernel)']
            else:
                hist['colour'] += 1
                out += ['  · exact oct_tint (by decide +kernel)']
        out += ['']
    assert hist == dict(core=28, even=22, full=12, colour=2)
    out += ['theorem mirror_eights : OnStock EvenCore pool7 :=', '  '+onstock(names)]
    save('lean_mirror_eight', 'TiltEight', out)


if __name__ == '__main__':
    check(main)
