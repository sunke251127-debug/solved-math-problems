"""Order ten, row 1. Reuse the 128 clips from the six-terminal-pair bank.
The chosen exits are checked against the quotient of each specific clip.
"""
from functools import cache
from lean_nine_ends import (start, wing, layout, shuffle, short_rows, tables, tag_list,
                            port_list, seat, arr, port, pose, transform, O)
from lean_assembly import points, nodes, opt_order, row
from lean_capes import dominoes
from lean_centre12 import save, check


def emit(n,out):
    save('lean_cove_ends',n,out)


@cache
def bank():
    return [wing(6,j) for j in range(128)]


@cache
def bodies():
    return list(dict.fromkeys(tuple(sorted(transform(set(C)-port(p,d),p,d,O,0,f)))
                               for C,P,_ in bank() for p,d in P for f in (False,True)))


BLOCK=14


def slices():
    return [range(j,min(j+BLOCK,len(bodies()))) for j in range(0,len(bodies()),BLOCK)]


def stocks():
    assert len(bodies())==1174
    names=[]
    for b in range(0,len(slices()),14):
        name=f'CoveBase{b//14}'
        names.append(name)
        out=start('TailCheck')
        for a,group in enumerate(slices()[b:b+14],b):
            out += [f'def branchP12row{i} : List Pt := {points(bodies()[i])}' for i in group]
            out += [f'def branchP12part{a} : Stock := '+arr(f'branchP12row{i}' for i in group)]
        emit(name,out)
    out=start(*names)
    out+=['def branchP12 : Stock := '+' ++ '.join(f'branchP12part{a}' for a in range(len(slices())))]
    emit('CoveStock',out)


@cache
def origins():
    out={}
    for j,(C,P,_) in enumerate(bank()):
        for z,(p,d) in enumerate(P):
            for f in (False,True):
                r=tuple(sorted(transform(set(C)-port(p,d),p,d,O,0,f)))
                out.setdefault(r,(j,z,f))
    return [out[x] for x in bodies()]


def marked(j):
    C,P,geo=bank()[j]
    title=f'fig6_{j}'
    name=f'CoveMark{j}'
    m,_,ports,_,_=layout(C,title,6)
    view=tables(C)[2]
    tags=shuffle(short_rows(C,6),view[1])
    pins=dominoes(C)
    assert len(pins)==12 and set(P)<=set(pins)
    parts=[]
    out=start('CoveClip','CoveRate','CoveStock',f'Bank6Group{j//8}')
    out+=['open Charge Saddle Saddle.Gauge C'+title,'',f'namespace {name}',tag_list(tags),
          port_list(m,ports),'def sites : List Seat := '+arr(map(seat,P)), '',
          'theorem shell : mesh.Correct := by','  unfold Layout.Correct','  decide +kernel','',
          f'theorem checked : mesh.CenterTable {title} order nextStep := by',
          '  apply mesh.center_table order nextStep',
          geo.rsplit('  · decide +kernel\n',1)[0].replace('  · unfold Layout.Correct\n    decide +kernel','  · exact shell').rstrip(),'',
          f'theorem identified : Identified {title} order mesh.block := checked.identify (by decide) shell','',
          f'def pins : List Seat := '+arr(map(seat,pins)),
          f'theorem extras : Buds {title} {title}.toFinset 12 pins := by decide +kernel','',
          'theorem limits : Pruned order 6 tags posts := by',
          '  refine ⟨?_,?_,?_⟩','  · unfold Matrix.legal','    decide +kernel',
          '  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem placed : SeatsAt {title} mesh.block posts sites := by',
          '  unfold SeatsAt','  decide +kernel','',
          f'theorem faces : ∀ s ∈ sites, Posed branchP12 {title}.toFinset s.1 (Seat.cap s).toFinset := by',
          '  intro s hs']
    if P:
        out+=['  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hs',
              '  rcases hs with '+'|'.join(['rfl']*len(P))]
    else:
        out+=['  exact (List.not_mem_nil hs).elim']
    witnesses=[]
    for z,(p,d) in enumerate(P):
        body=set(C)-port(p,d)
        x,y=[bodies().index(tuple(sorted(transform(body,p,d,O,0,f)))) for f in (False,True)]
        g,h=[pose((p,d,f)) for f in (False,True)]
        ref=seat((p,d))
        for f,key,a in [(False,x,g),(True,y,h)]:
            bit=str(f).lower()
            witnesses += [f'theorem test{z}{bit} : fitsTest {title} {ref} branchP12row{key} {a} {bit}=true := by',
                          '  decide +kernel','']
        out+=[f'  · exact fits_two (s:={seat((p,d))}) (i:={x}) (j:={y})',
              f'      (L:=branchP12row{x}) (K:=branchP12row{y}) rfl rfl {g} {h}',
              f'      test{z}false test{z}true']
        if origins()[x][0:2]==(j,z) or origins()[y][0:2]==(j,z):
            parts.append((z,x,y,g,h,ref))
    at=next(i for i,t in enumerate(out) if t.startswith('theorem faces'))
    out[at:at]=witnesses
    out+=['',f'theorem here : AtDozen branchP12 {title} := dozen_marked identified limits placed faces',
          '',f'end {name}','']
    emit(name,out)
    for group in range(0,len(parts),4):
        code=f'CoveRank{j}x{group//4}'
        out=start(name)+['open Charge Saddle Saddle.Gauge C'+title+' '+name,
                        'namespace '+code]
        for z,x,y,g,h,ref in parts[group:group+4]:
            i,b=ports[z]
            mask=((1<<m)-1)^(1<<i)
            G,V=nodes(*view,start=(mask,mask),choose_order=opt_order)
            assert not any(G[:6])
            bit=str(bool(b)).lower()
            out += [f'def fixed{z} : List (Row {m}) := [',
                    '  '+',\n  '.join(map(row,V))+']','',
                    f'theorem rate{z} : ResetCost (Saddle.cap {ref}) ({title}.toFinset \\ Saddle.cap {ref}) (!{bit}) 6 := by',
                    f'  apply {name}.checked.reset_cost {ref} {i} {bit} C{title}.rows fixed{z}',
                    '  · decide +kernel','  · decide +kernel','  · unfold QuotientData.Hits','    decide +kernel',
                    '  · unfold simple','    decide +kernel','  · decide +kernel','  · decide +kernel','']
            for f,key,a in [(False,x,g),(True,y,h)]:
                if origins()[key]!=(j,z,f): continue
                bit=str(f).lower()
                out += [f'theorem ready{key} : Rated branchP12row{key} :=',
                        f'  Rated.at_exit rate{z} {name}.extras (by decide +kernel) {a} {bit} test{z}{bit}',
                        '    (by decide +kernel) (by decide +kernel)','']
        emit(code,out+['end '+code])


@cache
def prices():
    out={}
    for j,(_,P,_) in enumerate(bank()):
        v=sorted({z for t,z,_ in origins() if t==j})
        for index,(t,z,_) in enumerate(origins()):
            if t==j:
                code=f'CoveRank{j}x{v.index(z)//4}'
                out[index]=(code,f'{code}.ready{index}')
    return out


def main():
    stocks()
    for j in range(128):
        marked(j)
    out=start(*[f'CoveMark{j}' for j in range(128)])
    out+=['theorem allDozenMarks : OnStock (AtDozen branchP12) (stock bank6) := by',
          '  change OnStock (AtDozen branchP12) '+arr(f'fig6_{j}' for j in range(128)),
          '  exact '+'('.join([f'OnStock.cons CoveMark{j}.here ' for j in range(128)]
                             +['OnStock.nil _'])+')'*128,'']
    emit('CoveMarked',out)


if __name__=='__main__':
    check(main)
