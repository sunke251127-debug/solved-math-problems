"""All 39 tree and symmetry pairs at order ten. Run without --write to check."""
import argparse
from itertools import combinations, permutations
from math import hypot, sqrt
from grid_gallery import DATA, pt, num, tag, text, INK
from lattice import Poset
from lattice_types import linear, motions, classify
from lean_ledgers import groups
from lean_ten_trees import samples

OUTPUT = DATA/'books10.svg'
COLORS = ('#f6b54b','#7dbae4','#72d3b7','#d6b6eb','#fb9c83','#e6ebf1','#405169')
EDGE = ('#365168','#a52b4b','#a52b4b')
ACCENT = '#913654'
MUTED = '#486478'
SCALE = 14
SIDE = SCALE/sqrt(3)
LABEL = {'C1': 'Asymmetric','C2-edge':'Half-turn','Cs-exchange':'Mirror / swaps',
         'Cs-preserve':'Mirror / keeps'}


def incidence(W,L,X):
    P=Poset(X)
    sectors=sorted(P.other,key=min)
    joins=[tuple(i for i,U in enumerate(sectors) if U & P.touch[t])
           for t in sorted(P.terminals)]
    edges={frozenset(i for i,d in u) for u in L}
    for f in permutations(range(len(W))):
        if any(W[i]!=len(U) for i,U in zip(f,sectors)):
            continue
        if {frozenset(f[i] for i in J) for J in joins if len(J)>1}==edges:
            break
    else:
        raise ValueError('No such incidence tree')
    colors={p:j for j,U in zip(f,sectors) for p in U}
    for t,J in zip(sorted(P.terminals),joins):
        assert 1<=len(J)<=3 and len(P.inter[t])==2*len(J)
        for p in P.inter[t]:
            colors[p]=6 if len(J)>1 else 5
    assert set(colors)==set(X) and len(X)==84
    return colors


def layout(W,L):
    m=len(W)
    g=[set() for _ in range(m+len(L))]
    for j,U in enumerate(L,m):
        for i,_ in U:
            g[i].add(j)
            g[j].add(i)

    def path(i,j,prev=None):
        if i==j:
            return [i]
        for k in sorted(g[i]):
            if k!=prev:
                line=path(k,j,i)
                if line:
                    return [i]+line

    spine=max((path(i,j) for i,j in combinations(range(m),2)),key=len)
    step=min(68,430/(len(spine)-1))
    coords={j:((i-(len(spine)-1)/2)*step,0) for i,j in enumerate(spine)}
    side=1
    for i in spine:
        for j in sorted(g[i]-set(spine)):
            x,y=coords[i]
            tail=g[j]-{i}
            if tail:
                k,=tail
                coords[j]=(x+side*32,side*28)
                coords[k]=(x+side*65,side*55)
            else:
                coords[j]=(x,side*55)
            side=-side
    assert len(coords)==len(g)
    Y=[v for u,v in coords.values()]
    return {j:(x,y-(min(Y)+max(Y))/2) for j,(x,y) in coords.items()}


def edge(a,b,c,d,w):
    yield tag('line',x1=a,y1=b,x2=c,y2=d,stroke=EDGE[w],
              stroke_width=2 if w==0 else 5,stroke_dasharray='6 3' if w==2 else 'none')


def sketch(x,y,W,L):
    pos={i:(x+u,y+v) for i,(u,v) in layout(W,L).items()}
    for j,J in enumerate(L,len(W)):
        for i,d in J:
            yield from edge(*pos[i],*pos[j],d)
    for j,(a,b) in pos.items():
        if j<len(W):
            yield tag('circle',cx=a,cy=b,r=16,fill=COLORS[j],stroke=INK,stroke_width=1.5)
            yield text(a,b+6,str(W[j]),17,INK,700)
        else:
            yield tag('rect',x=a-6,y=b-6,width=12,height=12,rx=2,fill=COLORS[6],
                      stroke=INK,stroke_width=1)


def plate(x,y,index,W,L,kind,sample):
    X=set(map(tuple,sample['cells']))
    colors=incidence(W,L,X)
    assert classify(motions(X))==kind
    label=LABEL[kind]
    yield f'<g id="frame-{index}-{kind}">'
    yield f'<title>Tree {index}. {label}. 84 hexagons.</title>'
    yield tag('rect',x=x,y=y,width=510,height=440,rx=14,fill='#fff',
              stroke='#c3d6dd' if kind=='C1' else '#bd8ca2',stroke_width=1.5)
    yield tag('rect',x=x+16,y=y+14,width=44,height=29,rx=5,fill=INK)
    yield text(x+38,y+35,f'{index:02d}',18,'white',700)
    yield text(x+176,y+35,f"{sample['stats'][6]:,} MIS",18,INK,600)
    yield text(x+401,y+35,label,19,MUTED if kind=='C1' else ACCENT,600)
    def angle(j):
        points={u:pt(*linear(j,0,*u)) for u in sorted(colors)}
        xx,yy=zip(*points.values())
        return max((max(xx)-min(xx)+1)/478,(max(yy)-min(yy)+2/sqrt(3))/221),j,points
    size,turn,coords=min(angle(i) for i in range(3))
    assert size*SCALE < 1
    px,py=zip(*coords.values())
    ox=x+255-SCALE*(min(px)+max(px))/2
    oy=y+163-SCALE*(min(py)+max(py))/2
    for u,(a,b) in sorted(coords.items()):
        yield tag('use',**{'xlink:href':'#cell'},x=ox+SCALE*a,y=oy+SCALE*b,fill=COLORS[colors[u]])
    if kind!='C1':
        cx = ox+SCALE*sum(px)/len(px)
        cy = oy+SCALE*sum(py)/len(py)
        Y = {linear(turn,0,*u) for u in coords}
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
    yield from sketch(x+255,y+354,W,L)
    yield '</g>'


def draw():
    yield ('<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
           'viewBox="0 0 1620 6110" width="1620" height="6110" '
           'font-family="DejaVu Sans,Arial,sans-serif">')
    yield '<title>The 32 incidence trees at order ten</title>'
    yield ('<desc>All 39 combinations. The 32 asymmetric examples come first. '
           'Each small numbered circle displays the area size. Grey cells are terminals. '
           'Squares represent shared terminals. The last seven panels mark a half-turn or axis.</desc>')
    corners = [(0,SIDE),(7,SIDE/2),(7,-SIDE/2),(0,-SIDE),(-7,-SIDE/2),(-7,SIDE/2)]
    xy = ' '.join(f'{num(a)},{num(b)}' for a,b in corners)
    yield '<defs>'+tag('polygon',id='cell',points=xy,stroke=INK,stroke_width=.75)+'</defs>'
    yield tag('rect',width=1620,height=6110,fill='#f0f5f9')
    yield text(810,55,'The 32 weighted incidence trees at order ten',40,INK,700)
    yield text(810,96,'39 combinations of tree and symmetry   /   84 cells per example   /   MIS counts maximum independent sets',21,MUTED)
    for i,(title,d) in enumerate([('Weight 1',0),('Weight 0',1),('Weight −1',2)]):
        x=196+215*i
        yield from edge(x,143,x+56,143,d)
        yield text(x+122,150,title,18,INK,600)
    for i,name in enumerate(['Private terminal','Shared terminal']):
        x=886+270*i
        yield tag('rect',x=x,y=132,width=36,height=22,rx=3,stroke=INK,fill=COLORS[i+5])
        yield text(x+136,150,name,18,INK,600)
    frames=list(groups()[0].values())
    for j,(tree,sym,sample) in enumerate(samples()):
        n=tree['index']
        W,L=frames[n-1]
        yield from plate(30+525*(j%3),182+455*(j//3),n,W,L,sym,sample)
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
    print('Verified 39 examples and their incidence trees.')
