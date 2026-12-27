"""Generate the geometric boards, port pairs and moment certificates for order 8."""
from lean_assembly import (sets,usable_ids,levels,atlas,tables,near,port,bump,turn,
                           Posts,transforms,moved,states,product,canon,arr,seat,points,
                           mesh_body,nodes,row,opt_order,shelling,file_start,end_file,
                           FOLDER,SAVED)
from lean_join import Core,Strip,pose
from lean_leaves import models
from lean_banks import STORE
from terminal import closed
import argparse, gzip
from functools import cache


def places(cells,site,choices):
 P=port(*site); assert P<=set(cells)
 R=sorted(set(cells)-P)
 return [turn(X,site) for X in choices if not bump(R,turn(X,site))]
@cache
def centers_list():return list(centers())
def centers():
 best,other=atlas(levels(),3)[0]
 for j,c in enumerate(best+other):
  P,order,_,_=tables(c)[2]
  sites=[]
  for i,a in enumerate(order):
   if a not in P.terminals:continue
   u,v=P.inter[a]
   p,=near(u)&near(v)&set(c)
   d=next(d for d in range(6) if port(p,d)=={u,v})
   s=p,d
   sites.append((s,i,a,a in P.sources,places(c,s,sets()[6])))
  ballots=list(states(P))
  for (s,i,a,_,X),(t,b,r,_,Y) in product([u for u in sites if u[3]],[u for u in sites if not u[3]]):
   need=min((z & ~(1<<a|1<<r)).bit_count() for f,z in ballots)
   yield j,c,s,t,i,b,X,Y,need


def map_S(P,g):return {moved(p,g) for p in P}
def match(s,t,g):
 return (moved(s[0],g)==t[0] and map_S(port(*s),g)==port(*t))
def all_orbits():
 saved=[]
 for j,c,s,t,i,b,X,Y,n in centers_list():
  if n!=2 or not X or not Y:continue
  G=list(transforms(c,set(c)))
  if any(j==r and any(match(s,a,g) and match(t,d,g) or match(s,d,g) and match(t,a,g) for g in G) for r,a,d in saved):continue
  saved.append((j,s,t))
  GA=[g for g in G if match(s,s,g) and match(t,t,g)]
  GB=[g for g in G if match(s,t,g) and match(t,s,g)]
  if GB:
   assert not GB[1:] and len(X)==len(Y)
   Y=[next(y for y in Y if set(y)==map_S(x,GB[0])) for x in X]
  good=[(u,v) for u,x in enumerate(X) for v,y in enumerate(Y) if (not GB or u<=v) and not bump(x,y)]
  yield len(saved)-1,j,c,s,t,i,b,X,Y,GB,good


Hub=models(Core,Strip)

def stem(j):return 'H' if j<0 else chr(65+j)
def base(j):return 'hubCells' if j<0 else 'other3_0' if j==4 else f'best3_{j}'

@cache
def frames():
    X=places(Hub,Posts['A'],sets()[8])
    L=[]
    for num,ch in enumerate('BC',20):
        Y=places(Hub,Posts[ch],sets()[6])
        good=[(u,v) for u,x in enumerate(X) for v,y in enumerate(Y) if not bump(x,y)]
        L.append((num,-1,Hub,Posts['A'],Posts[ch],None,None,X,Y,[],good))
    L+=list(all_orbits())
    assert len(L)==22 and sum(len(t[-1]) for t in L)==2101
    return L


def header(*mods):
    return file_start(*mods)+['set_option maxRecDepth 16000','set_option maxHeartbeats 16000000',
                              'open Hex.Frontier Hex.Table','attribute [local instance 2500] Hex.Table.bounded','']


def vault(j):
    name='Vault'+stem(j)
    pool=[f for f in frames() if f[1]==j]
    H=base(j)
    c=pool[0][2]
    if j<0:
        sx,sy=5,5
        cells=shelling({(x+sx,y+sy) for x,y in c})
        data,fields,view=tables(cells)
        mesh=mesh_body(name,data,fields,(sx,sy))
        stage=points([(x-sx,y-sy) for x,y in cells])
        out=header('PanelFit','HubShapes')+[mesh,'def listed : List Pt := '+stage,'']
    else:
        sx,sy=0,0
        data,fields,view=tables(c)
        out=header('PanelFit','Mid3'+stem(j))+[f'namespace {name}',f'open C{H}',f'abbrev listed := {H}','']
    _,_,m,_,_=data
    P,order,_,_=view
    ports={}
    for num,_,_,s,t,*_ in pool:
        for a in (s,t):
            idx,=[i for i,k in enumerate(order) if k in P.terminals and
                  {(x+sx,y+sy) for x,y in port(*a)} == P.inter[k]]
            assert (order[idx] in P.sources)==bool(a[1]%2)
            ports[a]=idx
    out += [f"""theorem geometry : mesh.CenterTable listed order nextStep := by
  apply mesh.center_table order nextStep
  · decide
  · unfold Layout.lists
    decide +kernel
  · unfold Layout.Correct
    decide +kernel
  · constructor
    · unfold Mesh.Verified
      decide +kernel
    · unfold QuotientData.Paths
      decide +kernel
    · unfold QuotientData.Project
      decide +kernel
    · unfold QuotientData.Exact
      decide +kernel
  · unfold Matrix.legal
    decide +kernel
  · unfold Links.accounts
    decide +kernel
"""]
    for s,i in ports.items():
        out += [f"""theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by
  apply mesh.socket_at (s:={seat(s)}) geometry.layout
  · decide +kernel
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
"""]
    for num,_,_,s,t,*_ in pool:
        i,r=ports[s],ports[t]
        cost=1 if j<0 else 2
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        bins,rs=nodes(*view,start=(full,z),choose_order=opt_order)
        assert not any(bins[:cost])
        out += [f'def cert{num} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','',
                f'theorem center{num} : Central {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) {cost} := by']
        if j<0:
            out+=['  rw [show hubCells.toFinset=listed.toFinset from same_iff.mp (by decide +kernel)]']
        out += [f'  refine geometry.center (s:={seat(s)}) (t:={seat(t)}) socket{i} socket{r}',
                f'    ?_ ?_ ?_ cert{num} ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  · decide +kernel','  · decide +kernel','  · decide +kernel','  · decide +kernel','']
    end_file(name,out+['end '+name,''])


def mask(C):
    def bit(p):
        x,y=p
        assert 0<=x+24<48 and y>=-24
        return x+24+48*(y+24)
    return hex(sum(1<<bit(p) for p in set(C)))


def board(name,j,c,s,X,k):
    H=base(j)
    W='add6' if k==6 else 'addP8'
    L=sets()[k]
    used=sorted(set(i for b in ('BC' if k==6 else 'A') for i in usable_ids(Hub,Posts[b],L)))
    emit_board(name,H,c,s,X,k,W,L,'HubShapes' if j<0 else 'Mid3'+stem(j),
               lambda i: f'Arms{k}G{used.index(i)//(6 if k==6 else 4)}')


def emit_board(name,H,c,s,X,k,W,L,body,maker):
    rem=[p for p in c if p not in port(*s)]
    marks=[]
    ids={}
    for i,a in enumerate(L):
        y=turn(a,s)
        tag=bump(rem,y)
        if not tag:
            r=X.index(y)
            ids[r]=i
            tag=f'.save {r}'
        marks.append(tag)
    assert len(ids)==len(X)
    imports=sorted(set(maker(i) for i in ids.values()))
    out=header('PanelFit',body,*imports)
    out += [f'namespace {name}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
    out += ['  '+',\n  '.join('⟨'+points(x)+f',{i},{mask(x)},{mask(closed(x))}⟩' for i,x in enumerate(X))+']','']
    out += [f'def trace : List Mark := {arr(marks)}','',
            f'theorem screen : Accepts {H} site {W} panes :=',
            '  accepts_of trace (by decide +kernel)','']
    p='BoardLimbs.nil site '+str(k//2)
    for i in reversed(range(len(X))):
        u=ids[i]
        rowname=W+'row'+str(u)
        p=f'BoardLimbs.add (s:=site) (X:={rowname}) (j:={i}) (u:={mask(X[i])}) (v:={mask(closed(X[i]))})\n    Arm{k}x{u}.ready (\n    {p})'
    out += [f'theorem allow : BoardLimbs site {k//2} panes :=','  '+p,'']
    if len(X)>24:
        out += ['private theorem section_ok {L : List Panel} {P : Panel → Prop} (n : ℕ)',
                '    (a : ∀ x ∈ L.take n, P x) (b : ∀ x ∈ L.drop n, P x) : ∀ x ∈ L, P x := by',
                '  intro x m','  rw [← List.take_append_drop n L] at m',
                '  exact (List.mem_append.mp m).elim (a x) (b x)','']
    out += [f'theorem board : Board {H} site {k//2} {len(X[0])} panes := by',
            '  refine ⟨?_,allow⟩','  unfold Panel.facts Panel.ok']
    if len(X)>24:
        out += ['  refine section_ok 10 ?_ ?_', '  · decide +kernel']*((len(X)-1)//10)
    out += ['  decide +kernel','',f'end {name}','']
    end_file(name,out)

@cache
def side_names():
    memo={}
    out={}
    for num,j,c,s,t,i,r,X,Y,g,good in frames():
        for ch,z,L,k in [('L',s,X,8 if j<0 else 6),('R',t,Y,6)]:
            key=(j,z,tuple(map(tuple,L)),k)
            name=memo.setdefault(key,'Pane'+str(num)+ch)
            out[num,ch]=name
    return out

def sides():
    done=set()
    names=side_names()
    for num,j,c,s,t,i,r,X,Y,g,good in frames():
        for ch,z,L,k in [('L',s,X,8 if j<0 else 6),('R',t,Y,6)]:
            name=names[num,ch]
            if name in done:continue
            board(name,j,c,z,L,k)
            done.add(name)


def board_proof(f):
    num,j,c,s,t,i,b,X,Y,G,good=f
    name='Pairing'+str(num)
    a=side_names()[num,'L']
    d=side_names()[num,'R']
    V='Vault'+stem(j)
    z=base(j)
    W='addP8' if j<0 else 'add6'
    w='true' if G else 'false'
    out=header(V,a,d)
    out += ['namespace '+name,'',
            f'def family := layouts {w} {z} {a}.panes {d}.panes','',
            'theorem valid : SoundStock 8 family :=',
            f'  sound_layout {w} {V}.center{num} {a}.board {d}.board',
            '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','']
    def token(x,y):
        hit=bump(x,y)
        return '('+','.join(hit.split()[1:])+')' if hit else '(0,0)'
    plan=[arr(token(x,y) for y in Y) for x in X]
    out += ['def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(plan)+']','',
            f'theorem screen : certified {a}.panes {d}.panes collision=true := by decide +kernel','',
            f'theorem invert : CanSwap {w} {z} {a}.panes {d}.panes := by']
    if G:
        out+=['  intro _',f'  refine ⟨{pose(G[0])},by decide +kernel,?_,?_⟩',
              '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel']
    else:
        out+=['  intro h;contradiction']
    out += ['',f'theorem cover : JoinsAt family {z} {seat(s)} {seat(t)} {W} add6 :=',
            f'  JoinsAt.of_matrix {a}.screen {d}.screen screen invert','',f'end {name}','']
    end_file(name,out)


def angular(S):
    n=len(S)
    assert n==len(set(S))
    X,Y=map(sum,zip(*S))
    a=b=0
    for x,y in S:
        x,y=n*x-X,n*y-Y
        u=x*x*x-3*x*y*y-y*y*y
        v=3*x*y*(x+y)
        a+=2*(u*u-v*v)+2*u*v+v*v
        b+=2*u*v+v*v
    return a*a+3*b*b


def archive():
    index={}
    for file in sorted(STORE.glob('k8_*.txt.gz')):
        with gzip.open(file,'rt',encoding='ascii') as stream:
            for i,line in enumerate(stream,1):
                C=[tuple(map(int,v.split(':'))) for v in line.split()]
                if C:
                    h=angular(C)
                    assert h not in index
                    index[h]=(file.name,i,canon(C))
    assert len(index)==2101
    return index


def moments(f,index,table):
    num,j,c,s,t,i,b,X,Y,G,good=f
    name='Prints'+str(num)
    mod='Pairing'+str(num)
    keys=[]
    for u,v in good:
        z=c+X[u]+Y[v]
        key=angular(z)
        file,r,rep=index.pop(key)
        assert rep==canon(z)
        table.append(f'{num},{u},{v},{file},{r},{key}')
        keys.append(key)
    emit_keys(name,mod,str(num),keys,8)


def emit_keys(name,mod,num,keys,k):
    parts=(len(keys)+89)//90 if len(keys)>170 else 1
    names=[f'Bits{num}G{z}' for z in range(parts)] if parts>1 else []
    out=header(mod,'KeyChunks',*names)
    out += ['namespace '+name,'open '+mod,'']
    chunks=[]
    for z in range(parts):
        slab=header(mod,'KeyChunks')+['namespace '+name,'open '+mod,''] if names else out
        for start in range(90*z,min(90*(z+1),len(keys)) if names else len(keys),18):
            p=keys[start:start+18]
            tag=f'segment{start}'
            chunks.append(tag)
            slab+=[f'def {tag} : List ℤ := '+arr(map(str,p)), '',
                   f'theorem {tag}_eq : ((family.drop {start}).take {len(p)}).map localKey={tag} := by',
                   '  decide +kernel','']
        if names:
            end_file(names[z],slab+['end '+name,''])
    out+=[f'def keys := '+' ++ '.join(chunks),'',
          f'theorem test : IdentifiesList family keys {k} := by',
          '  apply valid.identify','  unfold keys',
          '  exact '+ 'KeyChunks.done ('+'KeyChunks.next ('*(len(chunks)-1)+
          'KeyChunks.first segment0_eq'+''.join(') '+s+'_eq' for s in chunks[1:])+') (by decide +kernel)',
          '',f'end {name}','']
    end_file(name,out)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    for j in range(-1,5):
        vault(j)
    sides()
    index=archive()
    table=['frame,left,right,file,line,angular_key']
    for f in frames():
        board_proof(f)
        moments(f,index,table)
    assert not index
    guide=FOLDER.parent/'data'/'assembly8.csv'
    data='\n'.join(table)+'\n'
    if args.write:
        guide.write_text(data,encoding='utf-8',newline='\n')
    assert guide.read_text(encoding='utf-8')==data
    for name,s in SAVED.items():
        s=s.replace('lean_five.py','lean_catalogue8.py')
        path=FOLDER/(name+'.lean')
        if args.write:
            path.write_text(s,encoding='utf-8',newline='\n')
        if path.read_text(encoding='utf-8')!=s:
            raise ValueError(name)
    print('Verified',len(SAVED),'files')


if __name__=='__main__':
    main()
