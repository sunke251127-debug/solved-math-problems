"""Plot all eleven order-sixteen rows and the four extra symmetry witnesses."""
import argparse
from collections import Counter
import json
from math import hypot, sqrt
from grid_gallery import DATA, pt, num, tag, text, INK
from lattice import Poset
from lattice_types import linear, motions, classify
from rows16 import recover

OUTPUT = DATA/'sixteen.svg'
COLORS = ('#ffb341', '#81b9ec', '#83d9c1', '#e6ebf3')
ACCENT = '#913654'
MUTED = '#486478'
SCALE = 14
SIDE = SCALE/sqrt(3)

# Seven nodes, visited from the root, direct arms first, sorted as in rows16.py.
# This table only controls the drawing. Edges are read from cell coordinates.
SKETCH = [
    [(0,0),(-1,-1),(-1,1),(1,-1),(1,1),(2,1),(3,1)],
    [(0,0),(-1,0),(-2,0),(-3,0),(1,0),(2,0),(3,0)],
    [(0,0),(-1,0),(1,0),(2,0),(3,0),(4,0),(5,0)],
    [(0,0),(-1,0),(1,0),(2,-1),(3,-1),(2,1),(3,1)],
    [(0,0),(-1,-1),(-1,1),(-2,1),(-3,1),(1,0),(2,0)],
    [(0,0),(-1,-1),(-1,1),(1,0),(2,0),(3,0),(4,0)],
    [(0,0),(-1,-1),(1,1),(-1,1),(-2,1),(1,-1),(2,-1)],
    [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0)],
    [(0,0),(1,0),(2,0),(3,-1),(4,-1),(3,1),(4,1)],
    [(0,0),(-1,0),(-2,0),(1,0),(2,0),(3,0),(4,0)],
    [(0,0),(-1,0),(-2,0),(1,-1),(2,-1),(1,1),(2,1)],
]
LABEL = {'C1': 'Asymmetric', 'C2-edge': 'Half-turn', 'Cs-exchange': 'Reflection'}


def unpack(v, index):
    cells = {tuple(p) for p in v['cells']}
    row, arms, _ = recover(cells)
    assert row == tuple(v['signature']) and classify(motions(cells)) == v['symmetry']
    P = Poset(cells)
    links = [set().union(*(P.faces[p] for p in C)) for C in P.other]
    g = [{j for j, U in enumerate(links) if i!=j and U&V} for i,V in enumerate(links)]
    q = list(map(len, links))
    r, = [i for i,t in enumerate(q) if t == 8 or (t == 4 and len(g[i]) == 4)
          or (t == 6 and sum(q[j]==6 for j in g[i])>=2)]

    def descend(i, f):
        if q[i] == 4:
            j, = g[i]-{f}
            tree, order = descend(j, i)
            return tree, [i]+order
        branch = sorted(descend(j, i) for j in g[i]-{f})
        return tuple(t for t, _ in branch), [i]+[k for _, w in branch for k in w]

    trails = [sorted(descend(i,r) for i in g[r] if q[i]==m) for m in (6,4)]
    assert tuple(tuple(t for t, _ in trail) for trail in trails) == arms
    order = [r]+[k for trail in trails for _, w in trail for k in w]
    pos = dict(zip(order, SKETCH[index]))
    assert len(set(pos.values())) == len(pos) == len(g) == 7
    kind = {i: 0 if i==r else 1 if q[i]==4 else 2 for i in pos}
    arrows = []
    for i in pos:
        for j in sorted(g[i], key=pos.get):
            if kind[i]==1 or (i==r and kind[j]==2):
                arrows.append((i,j))
                assert abs(pos[i][0]-pos[j][0])==1 and abs(pos[i][1]-pos[j][1])<=1
    assert len(arrows)==6
    colors = {p: kind[i] for i,C in enumerate(P.other) for p in C}
    for t, C in P.inter.items():
        U = [i for i,s in enumerate(links) if t in s]
        assert 1<=len(U)<=2
        for p in C:
            colors[p] = 3 if len(U)==2 else kind[U[0]]
    assert set(colors)==cells and Counter(colors.values())[3]==24
    return colors, kind, pos, arrows


def sketch(x, y, kind, pos, arrows):
    lo, hi = min(a for a,b in pos.values()), max(a for a,b in pos.values())
    P = {i:(x+(a-(lo+hi)/2)*47,y+b*26) for i,(a,b) in pos.items()}
    for i,j in arrows:
        a,b = P[i]
        c,d = P[j]
        z = hypot(c-a,d-b)
        u,v = (c-a)/z,(d-b)/z
        yield tag('line',x1=a,y1=b,x2=c-14*u,y2=d-14*v,stroke=INK,stroke_width=1.8)
        tri = [(c-10*u,d-10*v),(c-18*u-4*v,d-18*v+4*u),(c-18*u+4*v,d-18*v-4*u)]
        yield tag('polygon',points=' '.join(f'{num(h)},{num(k)}' for h,k in tri),fill=INK)
    for i,(a,b) in P.items():
        yield tag('circle',cx=a,cy=b,r=9 if kind[i]==0 else 8,fill=COLORS[kind[i]],
                  stroke=INK,stroke_width=1.25)

def plate(v, index, x, y):
    colors, kind, pos, arrows = unpack(v,index)
    sig = ', '.join(map(str,v['signature']))
    name = v['symmetry']
    label = LABEL[name]
    yield f'<g id="row-{index+1}-{name}">'
    yield f'<title>Row {index+1} ({sig}), {label.lower()}, 136 hexagons</title>'
    yield tag('rect',x=x,y=y,width=510,height=458,rx=14,fill='#fff',
              stroke='#c3d6dd' if name=='C1' else '#bd8ca2',stroke_width=1.5)
    yield tag('rect',x=x+16,y=y+14,width=44,height=29,rx=5,fill=INK)
    yield text(x+38,y+35,f'{index+1:02d}',18,'white',700)
    yield text(x+148,y+35,'('+sig+')',20,INK,700)
    yield text(x+416,y+35,label,19,MUTED if name=='C1' else ACCENT,600)

    # The same rotation is used throughout, with no scaling between panels.
    coords = {u:pt(*linear(2,0,*u)) for u in sorted(colors)}
    px,py = zip(*coords.values())
    assert (max(px)-min(px)+1)*SCALE<493 and (max(py)-min(py))*SCALE+2*SIDE<304
    ox = x+255-SCALE*(min(px)+max(px))/2
    oy = y+208-SCALE*(min(py)+max(py))/2
    for u,(a,b) in sorted(coords.items()):
        yield tag('use',**{'xlink:href':'#cell'},x=ox+SCALE*a,y=oy+SCALE*b,fill=COLORS[colors[u]])
    if name!='C1':
        cx = ox+SCALE*sum(px)/len(px)
        cy = oy+SCALE*sum(py)/len(py)
        Y = {linear(2,0,*u) for u in coords}
        (i,m), = (p for p in motions(Y) if p!=(0,0))
        if m:
            a,b = max(((2*o[0]+o[1]+2*h+k, -sqrt(3)*(o[1]+k))
                       for o in ((1,0),(0,1)) for h,k in [linear(i,m,*o)]),
                      key=lambda w:hypot(*w))
            z = hypot(a,b)
            a,b = a/z,b/z
            dots = [(u*SCALE+ox-cx)*a+(v*SCALE+oy-cy)*b for u,v in coords.values()]
            start,end = min(dots)-13,max(dots)+13
            for c,w in (('#fff',4),(ACCENT,2)):
                yield tag('line',x1=cx+a*start,y1=cy+b*start,x2=cx+a*end,y2=cy+b*end,
                          stroke=c,stroke_width=w,stroke_dasharray='8 4')
        else:
            assert i==3
            yield tag('circle',cx=cx,cy=cy,r=6,fill='#fff',stroke=ACCENT,stroke_width=2)
            yield tag('circle',cx=cx,cy=cy,r=3,fill=ACCENT)
    yield from sketch(x+255,y+407,kind,pos,arrows)
    yield '</g>'


def draw():
    data = json.loads((DATA/'sixteen.json').read_text(encoding='utf-8'))
    base = data['shapes']
    assert len(base)==11 and len(data['paired'])==4
    yield ('<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
           'viewBox="0 0 1620 2620" width="1620" height="2620" '
           'font-family="DejaVu Sans,Arial,sans-serif">')
    yield '<title>All eleven area trees at order 16</title>'
    yield ('<desc>Fifteen examples with 136 cells each. The final rows show all three '
           'possible symmetry groups for trees 2 and 7. Arrows go from zero to one.</desc>')
    corners = [(0,SIDE),(7,SIDE/2),(7,-SIDE/2),(0,-SIDE),(-7,-SIDE/2),(-7,SIDE/2)]
    xy = ' '.join(f'{num(a)},{num(b)}' for a,b in corners)
    yield '<defs>'+tag('polygon',id='cell',points=xy,stroke=INK,stroke_width=.75)+'</defs>'
    yield tag('rect',width=1620,height=2620,fill='#f1f6f8')
    yield text(810,54,'The eleven area trees at order 16',41,INK,700)
    yield text(810,94,'136 hexagons per example     /     (root ports, root degree, leaves, direct leaves)',22,MUTED)
    for i,name in enumerate(('Root','Hub','Sink','Shared cells')):
        u = 398+223*i
        yield tag('rect',x=u,y=119,width=30,height=21,rx=3,stroke=INK,fill=COLORS[i])
        yield text(u+111,y=137,words=name,size=20,bold=600)
    for j,i in enumerate([0,2,3,4,5,7,8,9,10]):
        yield from plate(base[i],i,30+525*(j%3),170+474*(j//3))
    yield text(810,1631,'Only rows 02 and 07 can have nontrivial symmetry',26,INK,700)
    for j,i in enumerate([1,6]):
        variants = [base[i]]+[v for v in data['paired'] if v['signature']==base[i]['signature']]
        assert [v['symmetry'] for v in variants]==list(LABEL)
        for k,v in enumerate(variants):
            yield from plate(v,i,30+525*k,1660+474*j)
    yield '</svg>'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    assert __debug__
    svg = '\n'.join(draw())+'\n'
    if args.write:
        OUTPUT.write_text(svg,encoding='utf-8',newline='\n')
    assert OUTPUT.read_text(encoding='utf-8')==svg
    print('Verified 15 witnesses and their rooted trees.')
