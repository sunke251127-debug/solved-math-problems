"""One shared four-cell terminal, with the odd side fixed up to reflection."""
import argparse
from lean_six_tips import (all_bodies,all_tails,leaders,mod,save,addmod,header,tailmod)
from lean_six_frames import (token,stamp,recover,guide,points,arr,tables,shelling,mesh_body,
                             nodes,row,opt_order,end_file,bump)
from lean_catalogue8 import mask,closed
from lean_banks import rows
from lean_join import front
from lean_five import chunks


def base(k,i,X):
    sx=2-min(x for x,y in X+list(front))
    sy=2-min(y for x,y in X+list(front))
    U=shelling({(x+sx,y+sy) for x,y in set(X)|front})
    raw=[(x-sx,y-sy) for x,y in U]
    sizes,fields,view=tables(U)
    P,order,_,_=view
    m=len(order)
    a,=[a for a in P.terminals if {(x+sx,y+sy) for x,y in front}==P.inter[a]]
    assert a not in P.sources
    ix=order.index(a)
    full=(1<<m)-1
    bins,rs=nodes(*view,start=(full,full^(1<<ix)),choose_order=opt_order)
    assert not any(bins[:k//2]),(k,i,bins)
    name=f'Fix{k}x{i}'
    ref=f'branch{k}row{i}'
    return [mesh_body(name,sizes,fields,(sx,sy)),
            f'def cells : List Pt := {points(raw)}',
            f'def choices : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','',
            'theorem geometry : mesh.CenterTable cells order nextStep := by',
            '  apply mesh.center_table order nextStep','  · decide',
            '  · unfold Layout.lists;decide +kernel','  · unfold Layout.Correct;decide +kernel',
            '  · constructor','    · unfold Mesh.Verified;decide +kernel',
            '    · unfold QuotientData.Paths;decide +kernel','    · unfold QuotientData.Project;decide +kernel',
            '    · unfold QuotientData.Exact;decide +kernel','  · unfold Matrix.legal;decide +kernel',
            '  · unfold Links.accounts;decide +kernel','',
            f'theorem inlet : mesh.Socket basePair.toFinset {ix} := by',
            '  apply mesh.socket_at (s:=((0,0),0)) geometry.layout',
            '  · decide +kernel','  · decide +kernel','  · unfold QuotientData.Hits;decide +kernel','',
            f'theorem valid : BaseCost (basePair++{ref}).toFinset basePair.toFinset true {k//2} := by',
            f'  rw [show (basePair++{ref}).toFinset=cells.toFinset from same_iff.mp (by decide +kernel)]',
            '  refine geometry.base_cost (s:=((0,0),0)) inlet ?_ choices ?_ ?_',
            '  all_goals first | (unfold simple;decide +kernel) | decide +kernel','',
            'end '+name,'']


def panel(txt,i,X):
    return '⟨'+txt+f',{i},{mask(X)},{mask(closed(X))}⟩'


def each(uses,P):
    b='EachPanel.nil ('+P+')'
    for u in reversed(uses):
        b='EachPanel.cons ('+u+') (\n    '+b+')'
    return b


def left(k):
    names=[]
    B=all_bodies(k)
    ns=[]
    part=[]
    n=len(B[0])+2
    P=f'AtLeft {k//2} {n}'
    for j,chunk in chunks(leaders(k),6):
        name=f'Side{k}x{j}'
        ns.append(name)
        out=header('PairPanels','Leaves'+str(k))
        for _,i in chunk:
            out+=base(k,i,B[i])
        ids=[i for _,i in chunk]
        pane=f'head{k}x{j}'
        part.append(pane)
        out+=[f'def {pane} : List Panel := [','  '+',\n  '.join(panel(f'branch{k}row{i}',i,B[i]) for i in ids)+']','']
        proof=[]
        for i in ids:
            proof+=[f'AtLeft.ready (j:={i}) (u:={mask(B[i])}) (v:={mask(closed(B[i]))}) Fix{k}x{i}.valid'+
                    ' (by unfold Panel.ok;decide +kernel) (by decide +kernel) rfl']
        out+=[f'theorem {pane}_ok : EachPanel ({P}) {pane} :=','  '+each(proof,P),'']
        end_file(name,out)
    out=header(*ns)
    name=f'Head{k}'
    L=f'left{k}'
    out+=[f'def {L} : List Panel := '+' ++ '.join(part),'',
          f'theorem {L}_ok : EachPanel ({P}) {L} :=','  '+' |>.append '.join(n+'_ok' for n in part),'',
          f'theorem {L}_covers : Heads branch{k} {L} := by','  unfold Heads','  decide +kernel','']
    end_file(name,out)
    return [B[i] for i in leaders(k)]


def right(k,l,X,Y,good):
    names=[]
    parts=[]
    L=f'left{k}'
    U=addmod(l)
    ok={v for u,v in good}
    P=f'AtRight {l//2} {len(Y[0])} {L}'
    for j,chunk in chunks(Y,32):
        name=f'Edge{k}x{j}'
        names.append(name)
        mods=sorted({mod(l,i) for i,y in chunk if i in ok})
        out=header(f'Head{k}',tailmod(l),*mods)
        pane=f'second{k}x{j}'
        parts.append(pane)
        out+=[f'def {pane} : List Panel := [','  '+',\n  '.join(
            panel(f'{U}row{i}',i,y) for i,y in chunk)+']','']
        inp=[]
        for i,y in chunk:
            inp+=[f'AtRight.ready (j:={i}) (u:={mask(y)}) (v:={mask(closed(y))}) Arm{l}x{i}.ready'+
                  ' (by unfold Panel.ok;decide +kernel) (by decide +kernel) rfl'
                  if i in ok else 'Or.inl (by decide +kernel)']
        out+=[f'theorem {pane}_ok : EachPanel ({P}) {pane} :=','  '+each(inp,P),'']
        end_file(name,out)
    name=f'Bar{k}'
    R=f'right{k}'
    out=header(*names)+['namespace '+name,'',
        f'def {R} : List Panel := '+' ++ '.join(parts),'',
        f'theorem {R}_ok : EachPanel ({P}) {R} :=','  '+' |>.append '.join(n+'_ok' for n in parts),'',
        f'theorem {R}_tail : {R}.map Panel.cells={U} := by decide +kernel','',
        f'def family := layouts false basePair {L} {R}','',
        'theorem valid : SoundStock 6 family :=',
        f'  pair_sound {L}_ok {R}_ok (by decide) (by rw [formula];decide)','',
        'def collision : List (List (ℕ × ℕ)) := [',
        '  '+',\n  '.join(arr(token(x,y) for y in Y) for x in X)+']','',
        f'theorem screen : certified {L} {R} collision=true := by decide +kernel','',
        'end '+name,'']
    end_file(name,out)


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    index=recover(['5-8','6-7','12'])
    items=[]
    for k,l in [(5,8),(7,6)]:
        X=left(k)
        Y=all_tails(l)
        good=[(u,v) for u,x in enumerate(X) for v,y in enumerate(Y) if not bump(x,y)]
        print(k,l,len(X),len(Y),len(good))
        assert len(good)==(225 if k==5 else 823)
        right(k,l,X,Y,good)
        stamp(k,f'Bar{k}',f'BarKeys{k}',((u,v,list(front)+X[u]+Y[v]) for u,v in good),index,items)
    stamp(12,'SoloStock','SoloKeys',((i,0,Y) for i,(_,_,Y) in enumerate(rows(6))),index,items)
    assert not index and len(items)==1176
    guide('pairs6.csv',items,args)
    save(args,'lean_six_pairs.py')


if __name__=='__main__':
    run()
