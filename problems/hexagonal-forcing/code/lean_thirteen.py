"""Regenerate the twelve-contact case by growing the last three core layers."""
import argparse
from collections import Counter
from functools import cache
from lean_five import chunks, onstock, file_start, end_file
from lean_shapes import (FOLDER,SAVED,precompute,points,arr,seat,coord,pose,transforms,canon,
                         children,ring,real_cells,step,near,hall_sets)
from lean_banks import rows
from lean_pins import exclude
from lattice import valid, adjacency, black, perfect, components

def start(*mods):
    return file_start(*mods)+['set_option maxRecDepth 14000','set_option maxHeartbeats 16000000','']


def hole(S):
    wall=set(S).union(*map(near,S))
    # Usually a bounded component is entirely adjacent to occupied cells.
    for U in components(wall-set(S)):
        if all(near(x)<=set(S)|U for x in U):
            return sorted(U)
    X,Y=zip(*S)
    box={(x,y) for x in range(min(X)-1,max(X)+2) for y in range(min(Y)-1,max(Y)+2)}
    return next(sorted(U) for U in components(box-set(S))
                if all(near(x)<=set(S)|U for x in U))


def test(anchors,lookup,i,B,hist,found,table):
    R=ring(B)
    nm=f'rim13x{i}'
    a=[f'def {nm} : List Seat := '+arr(map(seat,R)),
       f'theorem cycle13x{i} : Seat.check 12 {points(B)} {nm} {seat(R[-2])} {seat(R[-1])}=true := by',
       '  decide +kernel','']
    proof=[]
    for r,x,y in [(0,0,0),(2,0,1),(1,1,0)]:
        U=R[r::3]
        C=real_cells(B,U)
        if sum(j%2 for _,j in U)!=6:
            hist['ports']+=1
            proof+=['  · exact uneven (by decide +kernel)']
            continue
        G=adjacency(C)
        if len(C)!=49:
            hist['repeat']+=1
            proof+=['  · intro _ m',
                    f'    exact (show (Seat.model {points(B)} (Lanes.lane {x} {y} {nm})).toFinset.card ≠ H 6 from by rw [formula];decide +kernel) m.2.2.2 |>.elim']
            continue
        if not valid(C):
            hist['hole']+=1
            D=hole(C)
            p=f'hole (D:={points(D)}) (p:={coord(D[0])})'
        elif 2*sum(map(black,G))!=len(G):
            hist['colour']+=1
            p='unbalanced'
        elif not perfect(G):
            hist['hall']+=1
            X,Y=hall_sets(G)
            p=f'hall {points(X)} {points(Y)}'
        elif canon(C) in lookup:
            j=lookup[canon(C)]
            found.add(j)
            hist['listed']+=1
            trans=pose(next(transforms(anchors[j],C)))
            table.append(f'{i},{r},{j+1}')
            p=f'accepted (i:={j}) (L:=fig6_{j}) rfl {trans}'
        else:
            hist['pin']+=1
            X=list(B)+[p for s,j in U for p in (s,step(s,j),step(s,j+1))]
            assert len(X)==len(C)
            lab=f'Pins13x{i}p{r}'
            label=f'Seat.model {points(B)} (Lanes.lane {x} {y} {nm})'
            a.append(exclude(lab,X,6,label))
            proof+=[f'  · exact fun _ m => ({lab}.exclude m).elim']
            continue
        proof+=[f'  · exact fun _ => {p} (by decide +kernel)']
    a += [f'theorem cover13x{i} : Screen (stock bank6) 6 {points(B)} := by',
          f'  refine ⟨_,_,_,cycle13x{i},?_,?_,?_⟩']+proof+['']
    return a


@cache
def atlas():
    anchors=[A for _,_,A in rows(6)]
    return anchors,{canon(A):i for i,A in enumerate(anchors)}


def screen(name,items,j,memo):
    hist=Counter()
    anchors,lookup=atlas()
    found=set()
    a=start('SingleSeat','Bank6Data','PinForest','Volume13x'+str(j//20))
    a+=['open Hex.Table','attribute [local instance 2500] Hex.Table.bounded','']
    names=[]
    for i,B in items:
        a+=test(anchors,lookup,i,B,hist,found,memo[2])
        names.append(f'cover13x{i}')
    a += [f'theorem {name}_checked : OnStock (Screen (stock bank6) 6) pool13part{j} :=',
          '  '+onstock(names),'']
    end_file(name,a)
    memo[0].update(hist);memo[1].update(found)


def dump(args):
    for name,s in SAVED.items():
        base=FOLDER if name.startswith(('Pool','Volume')) else FOLDER/'twelve'
        p=base/(name+'.lean')
        s=s.replace('lean_five.py','lean_thirteen.py')
        if args.write:
            p.write_text(s,encoding='utf-8',newline='\n')
        if p.read_text(encoding='utf-8')!=s:raise ValueError(name)
    print('Verified',len(SAVED),'modules')


def volumes(L):
    for n in [11,12,13]:
        groups=[]
        imp=['PageMoves']
        for q,G in chunks(L[n],200):
            mod=f'Volume{n}x{q}'
            imp.append(mod)
            a=start('PageMoves')
            pages=[]
            for g,C in chunks(G,10):
                name=f'pool{n}part{20*q+g}'
                pages.append(name)
                a+=[f'def {name} : Stock := [',
                    '  '+',\n  '.join(points(B) for _,(_,B) in C)+']','']
            tag=f'volume{n}x{q}'
            a+=['def '+tag+' : List Stock := '+arr(pages),'']
            groups.append(tag)
            end_file(mod,a)
        a=start(*imp)
        a+=[f'def volumes{n} : Volumes := '+arr(groups),'',
            f'def pool{n} := volumes{n}.flatten.flatten','']
        end_file(f'Pool{n}',a)


def ticket(B,index):
    def verdict(S):
        if isinstance(S,str):return S
        C=canon(S)
        i=index[C]
        return f'.put {i} '+pose(next(transforms(C,S)))
    return '[\n      '+',\n      '.join(arr(verdict(t) for t in X) for X in children(B))+']'


def expansion(n,items,j,index):
    name=f'Extend{n}x{j}'
    base='Pool10' if n==10 else f'Volume{n}x{j//20}'
    a=start(base,f'Pool{n+1}')
    thms=[]
    for i,B in items:
        ref=f'out{n}x{i}'
        thms.append(ref)
        a+=[f'theorem {ref} : Ready pool{n+1} {points(B)} :=',
            f'  tested volumes{n+1} _ {ticket(B,index)} (by decide +kernel)','']
    a+=[f'theorem {name}_checked : OnStock (Ready pool{n+1}) pool{n}part{j} :=',
        '  '+onstock(thms),'']
    end_file(name,a)
    return name


def bundle(names,book=False):
    op='book' if book else 'page'
    expr=f'OnStock.start{"_book" if book else ""} {names[-1]}'
    for h in reversed(names[:-1]):
        expr='OnStock.cons_'+op+' '+h+' (\n    '+expr+')'
    return expr


def step_data(n,C):
    refs=[]
    P='Screen (stock bank6) 6' if n==13 else f'Ready pool{n+1}'
    for q,G in chunks(C,20):
        mods=[name for _,name in G]
        a=start(*mods)
        name=f'Batch{n}x{q}'
        v=[m+'_checked' for m in mods]
        if n==10:
            stock='('+' ++ '.join(f'pool10part{t}' for t,_ in G)+')'
            proof=' |>.add '.join(v)
        else:
            stock=f'volume{n}x{q}.flatten'
            proof=bundle(v)
        a+=[f'theorem {name}_done : OnStock ({P}) {stock} :=','  '+proof,'']
        refs.append(name)
        end_file(name,a)
    a=start(f'Pool{n}',*refs)
    names=[m+'_done' for m in refs]
    if n==10:
        # pool10 is a left fold of ++. Avoid expensive definitional
        # equality across two different parenthesizations of the same list.
        a=start('Pool10',*refs)
        proof=' |>.add '.join(m+'_checked' for m in C)
    else:
        proof=bundle(names,True)
    a+=[f'theorem table{n} : OnStock ({P}) pool{n} :=','  '+proof,'']
    end_file(f'Table{n}',a)


def build(L,args):
    assert [len(L[i]) for i in range(10,14)]==[596,1565,4104,10965]
    volumes(L)
    for n in range(10,13):
        lookup={B:i for i,B in enumerate(L[n+1])}
        names=[expansion(n,G,j,lookup) for j,G in chunks(L[n],10)]
        step_data(n,names)
        print('Checked certificate generation at size',n,flush=True)
    memo=[Counter(),set(),['core_index,lane,archive_line']]
    names=[]
    for j,G in chunks(L[13],10):
        name='Case13x'+str(j)
        screen(name,G,j,memo)
        names.append(name)
    step_data(13,names)
    print('The three boundary choices:',dict(memo[0]),len(memo[1]),'survivors')
    assert len(memo[1])==128 and memo[0]['listed']==130 and sum(memo[0].values())==32895
    crosswalk=FOLDER.parent/'data'/'single6.csv'
    text='\n'.join(memo[2])+'\n'
    if args.write:
        crosswalk.write_text(text,encoding='utf-8',newline='\n')
    assert crosswalk.read_text(encoding='utf-8')==text
    dump(args)


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    build(precompute(13),args)


if __name__=='__main__':
    run()
