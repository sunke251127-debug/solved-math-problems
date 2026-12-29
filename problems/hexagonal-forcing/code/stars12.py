"""Draw the 55 four-arm representatives at a common scale, indexed by Lean row."""
import argparse
import json
from math import sqrt
from grid_gallery import num, tag, text, pt, INK, DATA
from lean_star12 import B, family, shape, sides, lib, moments

OUT = DATA/'stars12.svg'
COLORS = ['#f9b340', '#90c8ee', '#8cdbcc', '#bcb7ec', '#f1a59b']
SCALE = 10.5
R = SCALE/sqrt(3)


def draw():
    rows = json.loads((DATA/'cuts12.json').read_text(encoding='utf-8'))['stars']['rows']
    series = family()
    assert len(rows) == len(series) == 55
    yield ('<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
           'viewBox="0 0 1540 2900" width="1540" height="2900" '
           'font-family="DejaVu Sans,Arial,sans-serif">')
    yield '<title>Order 12 | All 55 four-arm systems, modulo translations, rotations and reflections</title>'
    yield '<desc>Ten systems have a half-turn. The other 45 have no nontrivial grid motion.</desc>'
    corners = ((0, R), (SCALE/2, R/2), (SCALE/2, -R/2), (0, -R), (-SCALE/2, -R/2), (-SCALE/2, R/2))
    xy = ' '.join(f'{num(x)},{num(y)}' for x, y in corners)
    yield '<defs>'+tag('polygon', id='cell', points=xy, stroke=INK, stroke_width=.66)+'</defs>'
    yield tag('rect', width=1540, height=2900, fill='#fff')
    yield text(770, 51, 'The 55 four-arm minima at order 12', 36, bold=700)
    yield text(770, 91, '101 cells   /   13 in the hub and 22 per arm   /   row indices start at 0', 21)
    for i, name in enumerate(['Hub', 'Arm A', 'Arm B', 'Arm C', 'Arm D']):
        x = 415+152*i
        yield tag('rect', x=x, y=119, width=26, height=18, rx=2, stroke=INK, fill=COLORS[i])
        yield text(x+72, 135, name, 18)
    for rank, (index, order, archive, name) in enumerate(
            sorted(rows, key=lambda r: (r[3] == 'C1', r[0]))):
        q = series[index]
        assert order == list(lib(q))
        sym = name == 'C2-face'
        cells = shape(q)
        assert sym == moments(cells)[2] and len(set(cells)) == 101
        x, y = (rank%5)*304+18, 163+(rank//5)*246
        px, py = zip(*(pt(*p) for p in cells))
        cx = x+144-SCALE*(min(px)+max(px))/2
        cy = y+113-SCALE*(min(py)+max(py))/2
        yield f'<g id="row{index}">'
        yield f'<title>Row {index}, archive {archive}, {name}</title>'
        yield tag('rect', x=x, y=y, width=288, height=230, rx=8,
                  fill='#fff7e7' if sym else '#f1f6f9')
        kind = 'half-turn' if sym else 'asymmetric'
        yield text(x+144, y+24, f'Row {index:02}   /   {kind}', 16, bold=700)
        parts = [B]+[sides()[j][0][i] for j, i in enumerate(q)]
        for part, color in zip(parts, COLORS):
            yield f'<g fill="{color}">'
            for p in part:
                u, v = pt(*p)
                tx, ty = cx+u*SCALE, cy+v*SCALE
                assert x+10 < tx < x+278 and y+30 < ty < y+196
                yield f'<use xlink:href="#cell" x="{num(tx)}" y="{num(ty)}"/>'
            yield '</g>'
        yield text(x+144, y+216, '   /   '.join(f'{k:02}' for k in order), 15, '#36576d')
        yield '</g>'
    yield text(770, 2885, 'Arm labels below the drawings give the canonical tuple (A, B, C, D).', 17)
    yield '</svg>'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    raw = '\n'.join(draw())+'\n'
    if args.write:
        OUT.write_text(raw, encoding='utf-8', newline='\n')
    assert OUT.read_text(encoding='utf-8') == raw
    print('stars12.svg checked')
