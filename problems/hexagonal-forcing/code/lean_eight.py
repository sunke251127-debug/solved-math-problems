"""Orient the admissible six- and eight-end leaves on the joint path at k=8.
The physical 80 positive examples are checked separately by lean_banks.py.
"""
import argparse
from functools import cache
from lattice import near
from lean_join import (arr, seat, pose, SAVED, FOLDER, end_file, records,
                       transform, port, O, extend_rooms, emit_tails, place_at,
                       check_cell, Core, Strip, rows)
from lean_leaves import models
from lean_menus import layout, tables, atlas, precompute
from lean_five import file_start


@cache
def levels():
    return precompute(7)


@cache
def marked(k,j):
    cells=atlas(levels(),k)[0][0][j]
    title=f'best{k}_{j}'
    _,_,ports,geo,_=layout(cells,title,k)
    P,order,_,_=tables(cells)[2]
    out=[]
    for idx,_ in ports:
        D=P.inter[order[idx]]
        assert len(D)==2
        u,v=D
        C=near(u)&near(v)&set(cells)
        assert len(C)==1,(idx,D,C)
        p=next(iter(C))
        d=next(d for d in range(6) if port(p,d)==D)
        out.append((p,d))
    return cells,out,geo
def shape_info(k,ids):
    L=[]
    for j in ids:
        c,P,_=marked(k,j)
        for p,d in P:
            X=set(c)-port(p,d)
            for f in (False,True):
                L.append(tuple(sorted(transform(X,p,d,O,0,f))))
    return sorted(set(L))


def sides(k,j):
    _,P,geo=marked(k,j)
    title=f'best{k}_{j}'
    module=f'Menu{k}'+chr(65+j)
    name='Fixed'+str(k)+chr(65+j)
    lines=file_start('MarkedClip',module)
    lines += ['open Hex.Table Hex.Frontier Hex.Honey.Charge C'+title,
              'attribute [local instance 2500] Hex.Table.bounded','',
              f'namespace {name}',f'open {module}',
              'def sites : List Seat := '+arr(map(seat,P)), '',
              f'theorem identified : Identified {title} order mesh.block := by',
              '  apply identify mesh nextStep',
              geo.rsplit('  · decide +kernel\n',1)[0].rstrip(),'',
              f'theorem placed : SeatsAt {title} mesh.block posts sites := by',
              '  unfold SeatsAt','  decide +kernel','',f'end {name}','']
    end_file(name,lines)
    return name


def orient(k,ids,label):
    reps=shape_info(k,ids)
    names=[sides(k,j) for j in ids]
    lines=file_start(*names)
    lines+=records('branch'+label,reps)
    for j,name in zip(ids,names):
        title=f'best{k}_{j}'
        c,P,_=marked(k,j)
        lines += [f'theorem faces{name} : ∀ s ∈ {name}.sites,',
                  f'    Posed branch{label} {title}.toFinset s.1 (Seat.cap s).toFinset := by',
                  '  intro s hs',f'  simp only [{name}.sites,List.mem_cons,List.not_mem_nil,or_false] at hs',
                  '  rcases hs with '+'|'.join(['rfl']*len(P))]
        for p,d in P:
            body=set(c)-port(p,d)
            a,b=[reps.index(tuple(sorted(transform(body,p,d,O,0,f)))) for f in (False,True)]
            g=pose((p,d,False))
            h=pose((p,d,True))
            lines += [f'  · exact fits_two (s:={seat((p,d))}) (i:={a}) (j:={b})',
                      f'      (L:=branch{label}row{a}) (K:=branch{label}row{b}) rfl rfl {g} {h}',
                      '      (by decide +kernel) (by decide +kernel)']
        lines += ['']
    end_file('Faces'+label,lines)
    Y,C=extend_rooms(reps)
    emit_tails(label,Y,C,'TailCheck\nimport Faces'+label)
    print(label,len(reps),'body choices,',len(Y),'possible tails')
    return Y


def joins(write):
    six=orient(3,[0],'J6')
    eight=orient(4,[0,2],'J8')
    data={}
    for label,Y,letters in [('J6',six,'BC'),('J8',eight,'A')]:
        for letter in letters:
            W,M=place_at(Y,letter)
            tag=label+letter
            key='side'+tag
            data[tag]=W
            lines=file_start('HubSelect','Tails'+label)+records(key,W)
            lines += [f'def {key}code : List Mark := '+arr(M),'',
                      f'theorem {key}_pass : PostTest post{letter} add{label} {key} :=',
                      f'  post_of_review (K:={key}code) (by decide +kernel)','']
            end_file('Post'+tag,lines)
    accepted=[]
    table=['post,i,j,bank_index,file,line,collision_i,collision_j']
    archive=list(rows(8))
    for b in 'BC':
        X,Z=data['J8A'],data['J6'+b]
        assert (len(X),len(Z))==(12,4)
        for i,x in enumerate(X):
            for j,y in enumerate(Z):
                ok=(b=='B' or i in (0,2) or (i<9 and j!=1) or (i==9 and j==3) or (i==11 and j>=2))
                t=check_cell(8,models(Core,Strip),x,y,accepted)
                assert ok==t.startswith('.land')
                if ok:
                    u=accepted[-1]
                    file,line,_=archive[u]
                    table.append(f'{b},{i},{j},{u},{file},{line},,')
                else:
                    _,p,q=t.split()
                    table.append(f'{b},{i},{j},,,,{p},{q}')
    assert len(accepted)==80 and set(accepted)==set(range(80))
    path=FOLDER.parent/'data'/'plans8.csv'
    out='\n'.join(table)+'\n'
    if write:
        path.write_text(out,encoding='utf-8',newline='\n')
    assert path.read_text(encoding='utf-8')==out
    print('joint table',len(accepted),'cases and',len(set(accepted)),'representatives')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    joins(args.write)
    for name,s in SAVED.items():
        s=s.replace('lean_five.py','lean_eight.py').replace('lean_join.py','lean_eight.py')
        path=FOLDER/(name+'.lean')
        if args.write:
            path.write_text(s,encoding='utf-8',newline='\n')
        if path.read_text(encoding='utf-8')!=s:
            raise ValueError(name)
    print('Verified',len(SAVED),'attachment files')


if __name__=='__main__':
    main()
