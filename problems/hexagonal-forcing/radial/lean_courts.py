"""Lean certificates for the two layouts with thirteen ports."""
import argparse
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent/'code'))
from lean_yard import stand, press, order_rules, OUTPUT
from lean_radial import file
from courts import PAIRS, start, full_packet, S, action



def regions(name,A,order,groups):
    raw=[x for W in groups for x in W]
    n=len(raw)
    def pack(suf,deps,body):
        file('Rook'+name+suf,deps,
             'namespace Rook'+name+'\n\n'+body+'\nend Rook'+name,64000000)
    def rating(i,d):
        g='g'+str(i)
        if d==4:return 'canopy '+g, 'offers4 '+g
        if d==3:return 'awning '+g+' 2 1 0','offers3 '+g+' 1 0 (by decide)'
        if d==2:return 'awning '+g+' 1 0 0','offers2 '+g+' 1 0 0 (by decide)'
        assert d==1
        return 'awning '+g+' 0 0 0','offers1 '+g
    body=''
    mask=0
    offers=[]
    surfaces=[A]
    for i,(g,a) in enumerate(raw):
        U=set().union(*(action(S,f) for f in full_packet(g,a)))
        assert all(U.isdisjoint(B) for B in surfaces)
        surfaces.append(U)
        cap,s=rating(i,a)
        body+=f'def bay{i} : Bay := ⟨g{i},{cap}⟩\n'
        offers.append(s)
    for i,B in enumerate(surfaces,1):
        for x,y in B:
            assert -47<=x<=78 and -47<=y<=78 and i<32
            mask|=i<<(5*(128*(x+48)+y+48))
    body+='def lots : List Bay := ['+','.join(f'bay{i}' for i in range(n))+']\n'
    body+='def tags : ℕ := '+hex(mask)+'\n'
    base='Rook'+name+'Bays'
    pack('Bays','Rook'+name+' TwigFour TwigMap',body)
    parts=['' for i in range(5)]
    load=[0]*len(parts)
    for i in sorted(range(n),key=lambda i:-len(surfaces[1+i])):
        j=load.index(min(load))
        load[j]+=len(surfaces[1+i])
        parts[j]+=f'''
theorem marked{i} : Beacon tags {i+2} bay{i} := by
  unfold Beacon
  decide +kernel
'''
    for j,t in enumerate(parts):
        pack('Markers'+str(j),base,t)
    text='''theorem grid : Grid base.toFinset lots := by
  have v : Tags tags 2 lots :=
    ⟨'''+','.join(f'marked{i}'for i in range(n))+''',trivial⟩
  exact v.grid (by decide +kernel)
'''
    pack('Grid',' '.join('Rook'+name+'Markers'+str(i) for i in range(len(parts))),text)
    order_rules(name,tuple(map(len,groups)),offers,order)


def main(write=False):
    for name,design in PAIRS:
        _, order, groups = design
        counts = tuple(map(len,groups))
        Q = [g for group in groups for g,a in group]
        A = start(design)
        stand(name,22,A,Q)
        press(name,counts,order)
        regions(name,A,order,groups)
    base = HERE.parent/'formal' if HERE.name == 'code' else HERE/'formal'
    for name, text in OUTPUT.items():
        text = text.replace('by code/lean_radial.py', 'by radial/lean_courts.py')
        text = text.replace('by radial/lean_radial.py', 'by radial/lean_courts.py')
        text = text.replace('private theorem traceRows_complete', 'theorem traceRows_complete')
        p = base/(name+'.lean')
        if write and (not p.is_file() or p.read_text('utf8') != text):
            p.write_text(text, encoding='utf8', newline='\n')
        assert p.read_text('utf8') == text, name
    print('Checked', len(OUTPUT), 'modules for simultaneous outlets.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
