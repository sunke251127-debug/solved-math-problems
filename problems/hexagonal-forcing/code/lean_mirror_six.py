"""The 49-cell center with a reflection and a threefold rotation.

Generate the three pairs of sockets and the eight pin certificates.
The Lean checks also verify the small patch at order six directly.
"""
import argparse
import json
from itertools import product
from lean_threefold import (DATA, archives, symmetries, mesh, socket, floor,
                            seat, port, FOLDER, header)

SEATS=[((1,4),0),((-5,1),2),((4,-5),4),((-1,5),1),((-4,-1),3),((5,-4),5)]


def center():
    for tag,i,X in archives(6):
        turns,mirrors=symmetries(X)
        if 2 in turns and mirrors:
            a=sum(x for x,y in X)
            b=sum(y for x,y in X)
            assert a%49==b%49==0
            return sorted((x-a//49,y-b//49) for x,y in X)
    raise ValueError('No center')


def save(name,out,write):
    f=FOLDER/'twelve'/(name+'.lean')
    s='\n'.join(out+['end MirrorSix','','end Hex.Honey.Grow',''])
    s=s.replace('code/lean_five.py','code/lean_mirror_six.py')
    if write:
        f.write_text(s,encoding='utf8',newline='\n')
    assert f.read_text(encoding='utf8')==s,name


def start(*imports):
    return header(*imports)+['open ThreeArms','open QuotientData',
        'set_option maxHeartbeats 85000000','set_option maxRecDepth 32000','',
        'namespace MirrorSix','']


def build_mesh(A,write):
    out,view,_=mesh('MirrorSix',A)
    out=['import SixGeometry']+out
    graph,order,up,down=view
    a,b=2-min(x for x,y in A),2-min(y for x,y in A)
    ids=[]
    for j,s in enumerate(SEATS):
        places={(x+a,y+b) for x,y in port(*s)}
        i,=[order.index(i) for i in graph.terminals if places<=graph.inter[i]]
        ids.append(i)
        assert bool(up[i])==(j>=3)
        socket(out,j,s,i)
    floor(out,view,'closed',6)
    out+=['theorem sharp : Optimal cells.toFinset 6 := by',
          '  apply table.optimal_floor (V\':=closed) (by decide)',
          '  · rw [(main_result.2.2 6 (by decide)).1]',
          '    decide +kernel','  decide +kernel','',
          'theorem rotation : ThreeArms.turn cells.toFinset=cells.toFinset := by decide +kernel',
          'theorem mirror : ThreeArms.reflect cells.toFinset=cells.toFinset := by decide +kernel','']
    save('MirrorMesh',out,write)
    return view,ids


def payments(view,ids,write):
    n=view[0].n
    full=(1<<n)-1
    z=full ^ sum(1<<i for i in ids)
    out=start('MirrorMesh','PairedFloor')
    choices=[]
    for bits in product([0,1],repeat=3):
        taken=[(j,i) for j,i in enumerate(ids) if bits[j%3]]
        a=full^sum(1<<i for j,i in taken)
        h=3+sum(bits)
        key='due'+''.join(map(str,bits))
        choices.append((a,h,key,taken))
        floor(out,view,key,h,(a,z))
        out+=[f'theorem check{key} : Floor order {a} {z} {h} {key}=true := by decide +kernel','']
    bill='0'
    for j,i in reversed(list(enumerate(ids))):
        bill=f'lost (g {i}) '+('true' if j<3 else 'false')+'+('+bill+')'
    out+=[f'def costs (g : Fin {n} → Bool) : ℕ := '+bill,'',
          'private theorem active {a b : Bool} (e : (a && !b)=true) : a=true ∧ b=false := by',
          '  cases a <;> cases b <;> simp at *','',
          f'theorem payment : MixedFloors order {z} (fun g => 6-costs g) := by',
          '  intro g','  have bound := three_pairs '+' '.join(f'(g {i})' for i in ids)]
    def descend(level,mask,pad):
        if level<3:
            i,j=ids[level],ids[level+3]
            out.append(pad+f'cases b{level} : (g {i} && !g {j}) with')
            for bit in [0,1]:
                out.append(pad+('| true =>' if bit else '| false =>'))
                descend(level+1,2*mask+bit,pad+'  ')
            return
        a,h,key,taken=choices[mask]
        out.append(pad+'rw [b0,b1,b2] at bound')
        out.append(pad+f'refine ⟨{a},{h},{key},?_,check{key},bound⟩')
        out.append(pad+'intro v w')
        cond=' ∨ '.join(f'v={i}' for j,i in taken) or 'False'
        out.append(pad+f'have m : {cond} :=')
        out.append(pad+f'  (by decide +kernel : ∀ v : Fin {n}, v ∉ decode {n} {a} → {cond}) v w')
        if taken:
            out.append(pad+'rcases m with '+'|'.join('rfl' for _ in taken))
            for j,i in taken:
                b='false' if j<3 else 'true'
                k=1 if j<3 else 2
                out.append(pad+f'· exact ⟨{b},by unfold simple;decide +kernel,(active b{j%3}).{k}⟩')
        else:
            out.append(pad+'exact m.elim')
    descend(0,0,'  ')
    save('MirrorBills',out+[''],write)
    return z


def assemble(z,write):
    out=start('MirrorBills','SixJoin','SocketList')
    ports=','.join(f'((Seat.cap {seat(s)}).toFinset,'+('true' if j<3 else 'false')+')'
                   for j,s in enumerate(SEATS))
    out+=[f'def basis : List Opening := [{ports}]','',
          'theorem separate : basis.Pairwise (fun p q => Apart p.1 q.1) := by',
          '  unfold basis Apart','  decide +kernel','',
          f'theorem sheet : PortSheet mesh cells {z} basis costs := by']
    for j,s in reversed(list(enumerate(SEATS))):
        tail='PortSheet.nil' if j==5 else f'w{j+1}'
        b='true' if j<3 else 'false'
        out+=[f'  have w{j} := table.enter (z:={z}) socket{j} {b} (by decide +kernel)',
              '    (by unfold simple;decide +kernel) (by decide +kernel) '+tail]
    out+=['  exact w0','',
          'theorem center : MirrorCentre cells.toFinset := by',
          '  refine ⟨?_,rotation,mirror,by decide +kernel⟩',
          '  have w := table.settle (k:=6) (count:=49) sheet payment separate (by decide +kernel)',
          '  rwa [show basis=sixPorts by decide +kernel] at w','']
    save('MirrorBase',out,write)


def generate(write):
    A=center()
    path=DATA/'mirror_center.json'
    body=json.dumps(A,separators=(',',':'))+'\n'
    if write:
        path.write_text(body,encoding='ascii',newline='\n')
    assert path.read_text(encoding='ascii')==body
    view,ids=build_mesh(A,write)
    z=payments(view,ids,write)
    assemble(z,write)
    print('Verified the mirror center, 6 marked ports and 8 conditional floors',ids)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
