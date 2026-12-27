"""Plot the nineteen local clips of the secondary minimizers.

The file order agrees with Grow.tileBank. Colouring only specifies
candidate ends, not whether a given placement extends to a disk.
"""
from pathlib import Path
from math import sqrt
import argparse
import json
from lean_banks import rows, joint_candidates
from lean_shapes import precompute, atlas
from lattice import Poset, canon, walk
from state import states

ROOT=Path(__file__).resolve().parents[1]


def tiles():
    small=precompute(7)
    for p,order in [(2,[0]),(3,[0]),(4,[0,2])]:
        good=atlas(small,p)[0][0]
        for j in order:
            yield p, f'best{p}_{j}', good[j]
    for p in [5,6]:
        take=joint_candidates(p)
        for i,(file,row,cells) in enumerate(rows(p)):
            if (file,row) in take:
                yield p,f'fig{p}_{i}',cells


def describe(p,name,cells):
    graph=Poset(cells)
    tags=list(states(graph))
    assert len(tags)==(12 if p==2 else 2**(p+3))
    assert min(b.bit_count() for _,b in tags)==p
    level=1 if p==2 else p
    ports={'source':[], 'sink':[]}
    for i in graph.terminals:
        positive=i in graph.sources
        if any(a>>i&1!=positive and b>>i&1 and b.bit_count()<=level for a,b in tags):
            continue
        pair=sorted(graph.inter[i])
        assert len(pair)==2
        ports['source' if positive else 'sink'].append(pair)
    for a in ports.values():
        a.sort()
        assert len(a)==2
    assert len(cells)==9*p-5
    return dict(lean=name,p=p,q=2*p,area=len(cells),rows=len(tags),
                cells=list(cells),candidate_ends=ports)


def draw(data):
    W,H=1440,1300
    navy='#15354B'
    soft='#41647B'
    pale='#DCE8ED'
    light='#F5F8FA'
    rust='#D65F35'
    teal='#087F79'
    result=[f'<svg width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
            'xmlns="http://www.w3.org/2000/svg" role="img">',
            '<title>联合最优六角系统的十九种截短图</title>',
            '<desc>每图标出两处候选共享源和两处候选共享汇，编号从零开始。</desc>',
            '<style>text{font-family:"Noto Sans CJK SC","Microsoft YaHei",sans-serif}'
            '.id{font-family:Consolas,monospace}</style>',
            f'<rect width="{W}" height="{H}" fill="#fff"/>']

    def text(x,y,line,size=17,fill=navy,weight=450,extra=''):
        result.append(f'<text x="{x}" y="{y}" fill="{fill}" font-size="{size}" '
                      f'font-weight="{weight}" {extra}>{line}</text>')

    def chip(x,y,col,label):
        result.append(f'<rect x="{x}" y="{y-14}" width="16" height="16" rx="3" fill="{col}"/>')
        text(x+24,y,label,17)

    text(38,54,'联合最优图的 19 种截短图',33,weight=700)
    text(40,91,'按格数排列。每个有色格对表示一个候选共享端分量。',19,soft)
    chip(978,57,teal,'源')
    chip(1062,57,rust,'汇')
    chip(1146,57,pale,'其余格')
    text(978,91,'同一区域至多共享一源一汇。',17,soft)
    for i,entry in enumerate(data):
        x0=38+344*(i%4)
        y0=120+225*(i//4)
        result.append(f'<g id="{entry["lean"]}"><title>{entry["lean"]}</title>')
        result.append(f'<rect x="{x0}" y="{y0}" width="332" height="212" rx="10" fill="{light}"/>')
        text(x0+14,y0+27,f'{i:02d}',18,navy,700)
        text(x0+52,y0+27,entry['lean'],17,soft,500,'class="id"')
        text(x0+316,y0+27,str(entry['area'])+' 格',16,soft,500,'text-anchor="end"')
        use={cell:colour for role,colour in [('source',teal),('sink',rust)]
             for pair in entry['candidate_ends'][role] for cell in pair}
        S=entry['cells']
        def face(q):return [(a*sqrt(3),-b) for a,b in walk(q)]
        def fit(s):
            xs,ys=zip(*(v for cell in s for v in face(cell)))
            return min(302/(max(xs)-min(xs)),154/(max(ys)-min(ys))), (max(xs)+min(xs))/2,(max(ys)+min(ys))/2
        choices=[]
        R=S
        for _ in range(3):
            choices.append((*fit(R),R))
            R=[(-b,a+b) for a,b in R]
        scale,x,y,T=max(choices,key=lambda it:it[0])
        for q,r in zip(S,T):
            v=' '.join(f'{x0+166+scale*(a-x):.2f},{y0+120+scale*(b-y):.2f}' for a,b in face(r))
            result.append(f'<polygon points="{v}" fill="{use.get(q,pale)}" '
                          'stroke="#466474" stroke-width="0.95" stroke-linejoin="round"/>')
        result.append('</g>')
    x,y=38+3*344,120+4*225
    text(x+10,y+27,'格数',17,soft)
    text(x+120,y+27,'图数',17,soft)
    text(x+220,y+27,'局部行数',17,soft)
    for i,h in enumerate([13,22,31,40,49]):
        selected=[d for d in data if d['area']==h]
        for dx,val in [(10,h),(120,len(selected)),(220,selected[0]['rows'])]:
            text(x+dx,y+63+i*31,val,19,navy,650)
    text(40,1276,'图形可旋转或反射。能否实际共享须另行检验拼接后的几何条件。',17,soft)
    text(1400,1276,'Grow.tileBank',16,soft,500,'text-anchor="end" class="id"')
    return '\n'.join(result+['</svg>',''])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    data=[describe(*t) for t in tiles()]
    assert len(data)==len({canon(d['cells']) for d in data})==19
    for path,value in [('data/tiles19.json',json.dumps(data,indent=1)+'\n'),
                       ('notes/tiles19.svg',draw(data))]:
        file=ROOT/path
        if args.write:
            file.write_text(value,encoding='utf8',newline='\n')
        if file.read_text(encoding='utf8')!=value:
            raise ValueError(path)
    print('19 incongruent clips, 76 candidate ends. Atlas checked.')


if __name__=='__main__':
    main()
