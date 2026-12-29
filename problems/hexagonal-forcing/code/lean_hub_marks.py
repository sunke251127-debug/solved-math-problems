"""Generate the compact local obstruction for a two-axis hub.

The 142 wing candidates are checked by lean_mirror_stop.py. Here we
normalize the chosen socket to postA, keeping each witness index.
"""
import argparse
from lean_nine_ends import put, start, arr
from lean_mirror_stop import beams
from nine_frames import Hub, port, turn, bump, extend_rooms


def generate(write):
    wings, _ = extend_rooms(beams())
    assert len(wings) == 142
    s = ((-1, 0), 2)
    body = [p for p in Hub if p not in port(*s)]
    marks = []
    hits = 0
    for Z in wings:
        X = turn(Z, s)
        mark = bump(body, X)
        if mark is None:
            hits += 1
            n = next(j for j, (x, y) in enumerate(X)
                     if x+y == 0 or abs(x-y) <= 1)
            mark = f'.save {n}'
        marks.append(mark)
    assert hits == 33
    out = start('HubCheck')
    out += ['def hubMarks : List Mark := '+arr(marks), '',
            'theorem hub_stops : HubBlock hubCells postA addRay :=',
            '  hubBlock_of_review (K:=hubMarks) (by decide +kernel)', '']
    put('HubMarks', out, write, script='lean_hub_marks')
    print('Verified 109 extra contacts and 33 axis obstructions at the hub')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    generate(p.parse_args().write)
