"""Plot the earliest verified example of each lattice stabilizer, in its model frame."""
from argparse import ArgumentParser
from math import sqrt
from lattice_types import example, labels, DATA

PATH = DATA/'stabilizers.svg'
TABLE = ('D6', 'D2-face', 'D2-edge', 'C2-edge', 'D3',
         'C1', 'Cs-exchange', 'C2-face', 'Cs-preserve', 'C3')
BLUE = '#1762ae'
RED = '#b03861'
INK = '#102f44'
ORANGE = '#f89b36'
HALF = sqrt(3)/2


def pt(x, y):
    return x+y/2, -HALF*y


def num(x):
    return ('%.3f' % (0 if abs(x) < .0005 else x)).rstrip('0').rstrip('.')


def tag(k, **args):
    return '<'+k+' '+' '.join(name.replace('_', '-')+'="'+
                              (num(v) if isinstance(v, float) else str(v))+'"'
                              for name, v in args.items())+'/>'


def text(x, y, words, size, color=INK, bold=400):
    return tag('text', x=x, y=y, font_size=size, font_weight=bold, fill=color,
               text_anchor='middle')[:-2]+'>'+words+'</text>'


def line(a, b, c):
    dx, dy = b[0]-a[0], b[1]-a[1]
    count = max(1, round(sqrt(dx*dx+dy*dy)/11)) if c == BLUE else 1
    def point(t):
        return num(a[0]+t*dx)+' '+num(a[1]+t*dy)
    arc = .64 if c == BLUE else 1
    d = ' '.join('M'+point(i/count)+' L'+point((i+arc)/count) for i in range(count))
    return tag('path', d=d, stroke=c, fill='none', stroke_width=2.2)


def pin(x, y):
    return tag('circle', cx=x, cy=y, r=5, fill=ORANGE, stroke=INK, stroke_width=1.8)


def panel(i, name):
    k = next(t for t in range(1, 7) if name in labels(t))
    shape = example(k, name)
    P = [pt(*p) for p in shape['cells']]
    left = 20 + 296*(i % 5)
    top = 12 + 336*(i//5)
    cx, cy = left+138, top+198
    mx, my = (min(x)+max(x) for x in zip(*P))
    mx, my = mx/2, my/2
    scale = min(92, 230/(2*max(abs(x-mx) for x, y in P)+1),
                202/(2*max(abs(y-my) for x, y in P)+2/sqrt(3)))

    def screen(x, y):
        return cx+(x-mx)*scale, cy+(y-my)*scale

    yield tag('rect', x=left, y=top, width=276, height=318, rx=9, fill='#f5f8fa')
    yield text(cx, top+34, name.replace('-', ' / '), 23, bold=700)
    yield text(cx, top+61, f'k = {k},   h = {len(P)}', 18, '#405e72')
    r = 1/sqrt(3)
    corners = ((0, r), (.5, r/2), (.5, -r/2), (0, -r), (-.5, -r/2), (-.5, r/2))
    for x, y in P:
        points = ' '.join(','.join(map(num, screen(x+a, y+b))) for a, b in corners+corners[:1])
        yield tag('polygon', points=points, fill='#d4ebe8', stroke=INK, stroke_width=1.05,
                  stroke_linejoin='round')
    x, y = screen(.5 if name.endswith('-edge') else 0, 0)
    near = [(HALF, -.5), (.5, -HALF), (0., -1.), (-.5, -HALF), (-HALF, -.5), (-1., 0.)]
    for h in shape['stabilizer']:
        if not h['mirror']:
            continue
        j = h['turn']
        a, b = near[j]
        # The point chosen on a single mirror may lie outside the drawing.
        # Orthogonally project the panel centre onto this same full line.
        t = a*(cx-x)+b*(cy-y)
        X, Y = x+a*t, y+b*t
        def endpt(sign):
            u, v = a*sign, b*sign
            lengths = [(124-(X-cx)*(1 if u>0 else -1))/max(abs(u), 1e-7),
                       (112-(Y-cy)*(1 if v>0 else -1))/max(abs(v), 1e-7)]
            return X+min(lengths)*u, Y+min(lengths)*v
        yield line(endpt(-1), endpt(1), BLUE if j % 2 else RED)
    if name != 'C1' and not name.startswith('Cs'):
        yield pin(x, y)


def render():
    rows = ['<svg xmlns="http://www.w3.org/2000/svg" width="1500" height="744" viewBox="0 0 1500 744">',
            '<title>Ten lattice stabilizers of area-minimal benzenoids</title>',
            '<desc>Each panel shows the earliest order for that stabilizer. The dashed and solid lines distinguish the two actions on the bipartition.</desc>',
            '<rect width="1500" height="744" fill="white"/>',
            '<g font-family="Arial, Helvetica, sans-serif">']
    for i, s in enumerate(TABLE):
        rows.extend(panel(i, s))
    rows.extend([line((236, 706), (294, 706), BLUE), text(411, 713, 'Exchanges colours', 21),
                 line((601, 706), (659, 706), RED), text(776, 713, 'Preserves colours', 21),
                 pin(1011, 706), text(1119, 713, 'Rotation centre', 21), '</g>', '</svg>', ''])
    return '\n'.join(rows)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    result = render()
    if args.write:
        PATH.write_text(result, encoding='ascii', newline='\n')
    assert PATH.read_text('ascii') == result
    print('Recomputed all ten coordinate panels.')
