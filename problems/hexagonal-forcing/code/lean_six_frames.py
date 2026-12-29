"""Two-attachment frames for six, including both axes of the short middle."""
from functools import cache
import argparse,gzip
from lean_six_tips import header,all_tails,save,mod,addmod,O
from lean_catalogue8 import (places,Hub,Posts,centers_list,transforms,match,base,stem,bump,
                             turn,port,shelling,mesh_body,tables,points,arr,pose,seat,
                             nodes,row,opt_order,emit_board,emit_keys,end_file,canon,angular,
                             STORE,FOLDER,SAVED)
from lean_coverage8 import inclusion


Twin=[O,(1,0),(0,1),(-1,0),(0,-1)]


def base6(j):
    return 'twinBase' if j==-2 else base(j)


def geom(j):
    if j==-2:
        return 'MirrorAxes'
    return 'HubShapes' if j==-1 else 'Mid3'+stem(j)


def gauge(j):
    return 'Z' if j==-2 else stem(j)


def contacts(j,c,s,t,k,l,ident,ix=None,iy=None):
    X=places(c,s,all_tails(k))
    Y=places(c,t,all_tails(l))
    if j==-2:
        side=[]
        for v in X:
            reflect=sorted((b,a) for a,b in v)
            if sorted(v)<reflect:
                side+=[v,next(x for x in X if sorted(x)==reflect)]
        assert len(side)==len(X)==58
        X=side
        Y=[next(y for y in Y if {(-a,-b) for a,b in x}==set(y)) for x in X]
    good=[(i,r) for i,x in enumerate(X) for r,y in enumerate(Y)
          if (j!=-2 or i%2==0 and i<=r) and not bump(x,y)]
    return ident,j,c,s,t,ix,iy,X,Y,k,l,good


@cache
def all_frames():
    seen=[]
    frames=[]
    for j,c,s,t,i,b,_,_,n in centers_list():
        if n!=2:
            continue
        G=list(transforms(c,set(c)))
        for v,w,p,q in [(s,t,i,b),(t,s,b,i)]:
            if any(j==h and any(match(v,a,g) and match(w,d,g) for g in G) for h,a,d in seen):
                continue
            seen.append((j,v,w))
            F=contacts(j,c,v,w,2,6,len(frames),p,q)
            if not F[-1]:
                assert j==0 and q==11 and not F[8]
                continue
            frames.append(F)
    assert len(frames)==30 and sum(len(f[-1]) for f in frames)==1086
    for k,l in [(8,2),(4,6)]:
        for x in 'BC':
            frames.append(contacts(-1,Hub,Posts['A'],Posts[x],k,l,len(frames)))
    frames.append(contacts(-2,Twin,(O,0),(O,3),6,6,len(frames)))
    assert [len(f[-1]) for f in frames[30:]]==[312,243,546,425,521]
    return frames


@cache
def frozen(j):
    C=next(x[2] for x in all_frames() if x[1]==j)
    if j==-2:
        chosen=shelling({(x+4,y+4) for x,y in C})
        return chosen,tables(chosen)
    return C,tables(C)


def middle(j):
    H=base6(j)
    name='Central6'+gauge(j)
    aux=geom(j)
    if j==-1:
        return
    a,(dims,field,view)=frozen(j)
    P,order,_,_=view
    m=len(order)
    if j==-2:
        out=header('MirrorAxes')
        out+=[mesh_body(name,dims,field,(4,4)),
              'def listed := ('+points([(x-4,y-4) for x,y in a])+' : List Pt)','',
              'theorem geometry : mesh.CenterTable listed order nextStep := by',
              '  apply mesh.center_table order nextStep',
              '  · decide','  · unfold Layout.lists;decide +kernel',
              '  · unfold Layout.Correct;decide +kernel',
              '  · constructor','    · unfold Mesh.Verified;decide +kernel',
              '    · unfold QuotientData.Paths;decide +kernel',
              '    · unfold QuotientData.Project;decide +kernel',
              '    · unfold QuotientData.Exact;decide +kernel',
              '  · unfold Matrix.legal;decide +kernel','  · unfold Links.accounts;decide +kernel','']
        delta=4
    else:
        out=header('Vault'+stem(j))
        out+=[f'namespace {name}',f'open C{H}',f'theorem geometry : mesh.CenterTable {H} order nextStep := Vault{stem(j)}.geometry','']
        delta=0
    ids={}
    for u,j0,c,s,t,i,b,*_ in all_frames():
        if j0!=j:
            continue
        for v in (s,t):
            app=port(*v)
            ix,=[idx for idx,r in enumerate(order) if r in P.terminals and
                 {(x+delta,y+delta) for x,y in app}==P.inter[r]]
            ids[v]=ix
    for s,i in ids.items():
        out+=[f'theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by',
              f'  apply mesh.socket_at (s:={seat(s)}) geometry.layout',
              '  · decide +kernel','  · decide +kernel',
              '  · unfold QuotientData.Hits;decide +kernel','']
    for num,j0,c,s,t,*_ in all_frames():
        if j0!=j:
            continue
        i,r=ids[s],ids[t]
        cost=2 if j>=0 else 0
        full=(1<<m)-1
        bins,rs=nodes(*view,start=(full,full^(1<<i|1<<r)),choose_order=opt_order)
        assert not any(bins[:cost])
        out+=[f'def cert{num} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','',
              f'theorem pair{num} : Central {H}.toFinset (Seat.cap {seat(s)}).toFinset',
              f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) {cost} := by']
        if j==-2:
            out+=['  rw [show twinBase.toFinset=listed.toFinset from same_iff.mp (by decide +kernel)]']
        out+=[f'  refine geometry.center (s:={seat(s)}) (t:={seat(t)}) socket{i} socket{r}',
              f'    ?_ ?_ ?_ cert{num} ?_ ?_ ?_',
              '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
              '  · decide +kernel','  · decide +kernel','  · decide +kernel','  · decide +kernel','']
    end_file(name,out+['end '+name,''])


@cache
def panes():
    out={}
    memo={}
    for num,j,c,s,t,i,b,X,Y,k,l,good in all_frames():
        for hand,site,A,z in [('L',s,X,k),('R',t,Y,l)]:
            key=(j,site,z)
            nm=memo.setdefault(key,'Mat6x'+str(num)+hand)
            if j==-1 and z in (8,6):
                nm='Pane20L' if z==8 else 'Pane20R' if num==32 else 'Pane21R'
            out[num,hand]=nm
    return out


def mats():
    done=set()
    for num,j,c,s,t,i,b,X,Y,k,l,good in all_frames():
        for hand,v,A,z in [('L',s,X,k),('R',t,Y,l)]:
            name=panes()[num,hand]
            if name in done or name.startswith('Pane'):
                continue
            emit_board(name,base6(j),c,v,A,z,addmod(z),all_tails(z),geom(j),
                       lambda r:mod(z,r))
            done.add(name)


def token(x,y):
    hit=bump(x,y)
    return '('+','.join(hit.split()[1:])+')' if hit else '(0,0)'


def populate(f):
    num,j,c,s,t,i,b,X,Y,k,l,good=f
    H=base6(j)
    name=f'Store6x{num}'
    left,right=panes()[num,'L'],panes()[num,'R']
    center='Central6'+gauge(j) if j!=-1 else 'VaultH'
    fact=f'{center}.pair{num}' if j!=-1 else f'VaultH.center{20+num%2}'
    view='('+f'half {left}.panes)' if j==-2 else left+'.panes'
    w='true' if j==-2 else 'false'
    out=header(center,left,right)
    out+=['namespace '+name,'',
          f'def family := layouts {w} {H} {view} {right}.panes','',
          f'theorem valid : SoundStock 6 family :=',
          f'  sound_layout {w} {fact} {left}.board'+('.half_list' if j==-2 else '')+f' {right}.board',
          '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','',
          'def collision : List (List (ℕ × ℕ)) := [',
          '  '+',\n  '.join(arr(token(x,y) for y in Y) for x in X)+']','',
          f'theorem screen : certified {left}.panes {right}.panes collision=true := by decide +kernel','',
          f'theorem invert : CanSwap {w} {H} {left}.panes {right}.panes := by']
    if j!=-2:
        out+=['  intro h;contradiction','']
    else:
        out+=['  intro _',f'  refine ⟨{pose((O,3,False))},by decide +kernel,?_,?_⟩',
              '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel','',
              f'theorem axis : SecondAxis {H} {left}.panes {right}.panes := by',
              f'  refine ⟨{pose((O,0,True))},by decide +kernel,?_,?_⟩',
              '  · unfold flipPanel;decide +kernel','  · unfold flipPanel;decide +kernel','']
    out+=[f'theorem cover : JoinsAt family {H} {seat(s)} {seat(t)} {addmod(k)} {addmod(l)} :=']
    if j==-2:
        out+=[f'  JoinsAt.by_half {left}.screen {right}.screen {left}.board {right}.board screen invert axis']
    else:
        out+=[f'  JoinsAt.of_matrix {left}.screen {right}.screen screen invert']
    end_file(name,out+['','end '+name,''])


def recover(tags):
    index={}
    for suffix in tags:
        p=STORE/f'k6_{suffix}.txt.gz'
        with gzip.open(p,'rt',encoding='ascii') as f:
            for i,line in enumerate(f,1):
                C=[tuple(map(int,v.split(':'))) for v in line.split()]
                key=angular(C)
                assert key not in index
                index[key]=(p.name,i,canon(C))
    return index


def stamp(num,source,name,records,index,table):
    keys=[]
    for u,v,Z in records:
        key=angular(Z)
        file,r,rep=index.pop(key)
        assert rep==canon(Z)
        table.append(f'{num},{u},{v},{file},{r},{key}')
        keys.append(key)
    emit_keys(name,source,name,keys,6)


def guide(tag,table,args):
    path=FOLDER.parent/'data'/tag
    data='frame,left,right,file,line,angular_key\n'+'\n'.join(table)+'\n'
    if args.write:
        path.write_text(data,encoding='utf-8',newline='\n')
    assert path.read_text(encoding='utf-8')==data


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    for j in [-2,0,1,2,3,4]:
        middle(j)
    mats()
    index=recover(['F-2-8','F-4-6','2-6-6'])
    table=[]
    for f in all_frames():
        populate(f)
        num,j,c,s,t,i,b,X,Y,k,l,good=f
        stamp(num,f'Store6x{num}',f'Stamp6x{num}',
              ((u,v,c+X[u]+Y[v]) for u,v in good),index,table)
    assert not index and len(table)==3133
    guide('forks6.csv',table,args)
    save(args,'lean_six_frames.py')


if __name__=='__main__':
    run()
