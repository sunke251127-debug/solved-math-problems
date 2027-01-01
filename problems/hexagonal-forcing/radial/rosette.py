"""Independent finite check of the 24-cell kernel and 79-cell starting pattern.

The optional greedy search only compresses the coverage certificate in
RosetteMasks. Verification enumerates the uncompressed footprints too.
"""
import os
import sys
import argparse
from pathlib import Path

HERE = Path(__file__).resolve().parent
os.chdir(HERE.parent)
sys.path.append(str(HERE.parent / 'code'))
from outpost_search import (ast, re, seats, roots, Site, O, step, transform, product,
                            combinations, stamps, catalog, mini, closed, mark, coat)
from split38 import CORE


def find(P,Q,show=False):
 out=[]
 for a,L in enumerate(seats):
    trim=lambda x,t:[(i,m|mark(frozenset([min(Site(O,0).cap())]),t[0])) for i,G in enumerate(x) if not ((m:=mark(G,t[0]))&t[1])]
    M=[trim(P,t) for t in L]
    if sum(map(bool,M))<2:continue
    N=[trim(Q,t) for t in L]
    if show:print(a,list(map(len,M)),list(map(len,N)))
    for i,j in combinations(range(4),2):
        for x,u in M[i]:
            b=coat(u)
            for y,v in M[j]:
                if b&v:continue
                d=b|coat(v)
                for k in range(4):
                    if k in (i,j):continue
                    for z,w in N[k]:
                        if d&w:continue
                        out.append((a,i,j,k,x,y,z))
 return out
P,Q=[sorted(set(stamps(k)),key=sorted)for k in ("TrineStock","BridgeTable")]
import random
def shrink(seed):
    rng=random.Random(seed)
    pp,qq=P[:],Q[:]
    full=[[pp[i]for i in (16,24)],[qq[i]for i in (6,13)]]
    A=[full[0]+[u for u in pp if u not in full[0]],full[1]+[u for u in qq if u not in full[1]]]
    def good():
        M=find(*A)
        if len(M)!=2 or set(M)!={(1,0,2,1,0,1,1),(1,0,2,3,0,1,0)}:return False
        return True
    assert good(),find(*A)
    def smt(m):
        L=A[m]
        while True:
            opts=list(combinations(range(2,len(L)),2))
            rng.shuffle(opts)
            opts.sort(key=lambda p: (-len(L[p[0]]&L[p[1]])+rng.random()*7))
            for i,j in opts:
                old=L[:];L[i]&=L.pop(j)
                if L[i] and good():break
                L[:]=old
            else:break
    smt(0);smt(1)
    for m in (1,0,1,0):
        L=A[m]
        order=list(range(len(L)));rng.shuffle(order)
        for i in order:
            pts=sorted(L[i]);rng.shuffle(pts)
            for p in pts:
                old=L[i]
                L[i]-={p}
                if not L[i] or not good():L[i]=old
        smt(m)
    assert good()
    return sum(map(len,sum(A,[]))),[list(map(sorted,q))for q in A]

def full():
 return [P[16],P[24],Q[6],Q[13]]
def form(a,i,j,k,x,y,z):
 B=roots[a]
 t=seats[a]
 return B|step(P[x],t[i][0])|step(P[y],t[j][0])|step(Q[z],t[k][0])
def congruence(S,T):
 for r in (False,True):
    for a in range(6):
        U=transform(S,O,0,O,a,r)
        v=tuple(i-j for i,j in zip(min(T),min(U)))
        if transform(S,O,0,v,a,r)==T:yield v,a,r
V,W=map(lambda x:form(*x),find(P,Q))


def lean_data():
    masks = (HERE/'formal' if HERE.name == 'radial' else HERE.parent/'formal')/'RosetteMasks.lean'
    text = masks.read_text('utf8')
    def badges(prefix):
        for t in re.findall(r'^def '+prefix+r'\d+ : Badge := ⟨(.+)⟩$', text, re.M):
            yield tuple(frozenset(p) for p in ast.literal_eval(t))
    return list(badges('t')), list(badges('d'))


def portions(name):
    for T, S in catalog(name):
        for plugs in product(mini, repeat=len(S)):
            tops = [step(Y, s) for Y, s in zip(plugs, S)]
            if any((X-{s.p}) & closed(T) for X, s in zip(tops, S)):
                continue
            if any(closed(X) & Y for X, Y in combinations(tops, 2)):
                continue
            yield T-Site(O, 0).cap(), frozenset.union(*tops)


def diagram(kernel, badges):
    # Axial coordinates. One step has length 42, hexagon radius 42/sqrt(3).
    from math import sqrt
    region = roots[1].difference(*(t.cap() for t, _ in seats[1]))
    private = seats[1][3][0].cap()
    gates = [seats[1][i][0].cap() | step(badges[j][1],seats[1][i][0])
             for i,j in [(0,0),(2,1),(1,3)]]
    assert list(map(len,[region,private]+gates)) == [6,2,6,6,4]
    assert region.union(private,*gates) == kernel
    colors = ['#203e59','#bbd5cb','#cf8562','#e7b389','#8c99bc','#e1e8ed']
    parts = [region, private]+gates+[V-kernel]
    def point(p):
        i,j=p
        return (39+42*(i+j/2-.5),40+21*sqrt(3)*(12-j))
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="940" height="594" viewBox="0 0 940 594">',
           '<title>每张歧义表的最优实现都有同一个 79 格局部构型</title>',
           '<rect width="940" height="594" fill="#fafbf9"/>',
           '<g font-family="Arial,Microsoft YaHei,sans-serif" fill="#203e59">']
    def label(x,y,t,size=17,attr=''):
        out.append(f'<text x="{x:.3f}" y="{y:.3f}" font-size="{size}" {attr}>{t}</text>')
    R=42/sqrt(3)
    corners=[(0,-R),(21,-R/2),(21,R/2),(0,R),(-21,R/2),(-21,-R/2)]
    for s,c in zip(parts,colors,strict=True):
        for p in sorted(s):
            x,y=point(p)
            pts=' '.join(f'{x+a:.3f},{y+b:.3f}' for a,b in corners)
            out.append(f'<polygon points="{pts}" fill="{c}" stroke="#fafbf9" stroke-width="1.6"/>')
    for p,a in [((-1,7),'A'),((2,9),'B'),((6,2),'C')]:
        x,y=point(p)
        out.append(f'<circle cx="{x:.3f}" cy="{y:.3f}" r="15" fill="#fffdf6"/>')
        label(x,y+6,a,18,'font-weight="700" text-anchor="middle"')
    out.append('<path d="M646 50 V544" stroke="#c4d3dc"/>')
    label(681,83,'唯一的中心坐标系',25,'font-weight="700"')
    label(681,119,'24 格中心与 55 格外臂',17)
    for j,t in enumerate(['中心区域　6','专用端　2','三方端　6','三方端　6','二方端　4','五条臂　5 × 11']):
        y=166+40*j
        out.append(f'<rect x="683" y="{y-14}" width="19" height="16" rx="3" fill="{colors[j]}"/>')
        label(718,y,t)
    out.append('<path d="M681 400 H901" stroke="#c4d3dc"/>')
    label(681,436,'三个锚点的轴坐标',17,'font-weight="700"')
    for j,t in enumerate(['A   (−1, 7)','B   (2, 9)','C   (6, 2)']):
        label(683,470+31*j,t,17)
    out.extend(['</g>','</svg>'])
    return '\n'.join(out)+'\n'

def main(search=False, write=False):
    all_badges = lean_data()
    assert [len(row) for row in all_badges] == [8, 4]
    hints = [[s for s, room, arms in badges] for badges in all_badges]
    assert sum(len(s) for row in hints for s in row) == 31
    assert len(roots) == 6
    for name, tests, badges, count in zip(('TrineStock','BridgeTable'), (P,Q), all_badges,
                                          ((22,52,26),(10,14,14)), strict=True):
        raw = list(portions(name))
        assert (len(list(catalog(name))), len(raw), len(tests)) == count
        assert sorted({R|T for R,T in raw}, key=sorted) == tests
        for R,T in raw:
            assert any(S <= R|T and U <= R and Z <= T for S,U,Z in badges)
        print(name, count, 'terminal layouts, ordered placements, distinct footprints')
    assert find(*hints) == [(1,0,2,1,0,1,1),(1,0,2,3,0,1,0)]
    assert find(P,Q) == [(1,0,2,1,16,24,13),(1,0,2,3,16,24,6)]
    badges = all_badges[0][:2] + all_badges[1][:2]
    for (s, room, arms), entry in zip(badges, full(), strict=True):
        assert s <= entry and room|arms == entry
    assert list(congruence(V,W)) == [((8,-4),1,True)]
    kernel = roots[1]
    for t,b in [(0,0),(2,1),(1,3)]:
        kernel |= step(badges[b][1],seats[1][t][0])
    assert len(kernel)==24 and len(V)==79 and len(W)==79
    assert list(congruence(kernel,CORE)) == [((-2,-4),0,False)]
    triangle = {(-1,7),(2,9),(6,2)}
    assert triangle<=kernel
    A=[(x,i,r) for x in kernel for i in range(6) for r in (True,False)
       if transform(triangle,(-1,7),0,x,i,r)<=kernel]
    assert A==[((-1,7),0,False)]
    print('Two placements up to interchange of ternary ends, one up to reflection.')
    print('Kernel',len(kernel),'starter',len(V),'ordered anchor images',len(A))
    pic = HERE/'kernel.svg' if HERE.name == 'radial' else HERE.parent/'data'/'kernel.svg'
    svg = diagram(kernel,badges)
    if write:
        pic.write_text(svg,encoding='utf8',newline='\n')
    assert pic.read_text('utf8') == svg
    if search:
        cost, found = shrink(0)
        print('Greedy search', cost, 'cells')
        assert cost == 31
        assert found == [[sorted(s) for s in row] for row in hints]


if __name__ == '__main__':
    assert __debug__, 'checks require assertions'
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--search',action='store_true')
    parser.add_argument('--write',action='store_true',help='update kernel.svg')
    args=parser.parse_args()
    main(args.search,args.write)
