"""Prove the placement tests and key tables for the four nonempty
central frames at k=9. The previous archive is read one record at
a time for an independent cross-index, after constructing the lists.
"""
import argparse
import gzip
from functools import cache
from lean_pivots import (info, arms, arm_name, frame_name, header,
                         end_file, SAVED, FOLDER, OPTIONS)
from lean_wide_frames import mixed, bins32, glue
from lean_long_frames import mask, combine
from lean_wing_caps import turn, bump, pose, closed, port, points, arr, seat
from lean_catalogue8 import match, map_S, transforms
from lean_joint_frames import token
from catalogue import key

ROWS=3


@cache
def exchange(j,u,v):
    c,S=info(j)[:2]
    a,b=S[u],S[v]
    g=[f for f in transforms(c,set(c)) if match(a,b,f) and match(b,a,f)]
    assert len(g)<=1
    return g[0] if g else None


@cache
def plate(j,t):
    k=3
    name=f'Tray9c{j}p{t}'
    C,S=info(j)[:2]
    H=frame_name(j)+'.cells'
    s=S[t]
    ref='branchW'
    rem=[p for p in C if p not in port(*s)]
    L=arms()
    hit=[bump(rem,turn(x,s)) for x in L]
    chosen=[i for i,r in enumerate(hit) if not r]
    for u,v in [(0,1)]:
        if t==v and exchange(j,u,v):
            goal=[map_S(x,exchange(j,u,v)) for x in plate(j,u)[1]]
            chosen.sort(key=lambda i:goal.index(set(turn(L[i],s))))
    X=[turn(L[i],s) for i in chosen]
    marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
    n=ROWS
    parts=[]
    for a in range(0,len(chosen),n):
        ids=chosen[a:a+n]
        pkg=name+'x'+str(a)
        parts.append(pkg)
        out=header('NonaBoard',frame_name(j),*sorted({arm_name(d) for d in ids}))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{a+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[a:a+n]))+']','']
        for cost,fact,letter in [('PivotPins','limb','j')]:
            p=cost+'.nil site '+str(k+1)
            for i,f in reversed(list(enumerate(ids,a))):
                x=X[i]
                p=(f'{cost}.add (s:=site) (X:={ref}row{f}) ({letter}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    Lock9x{f}.{fact} (\n    {p})')
            out += [f'theorem {fact} : {cost} site {k+1} panes :=','  '+p,'']
        out += [f'theorem board : PivotBoard {H} site {k+1} {len(X[0])} panes := by',
                '  refine ⟨?_,limb⟩','  unfold Panel.facts Panel.ok','  decide +kernel','',
                f'end {pkg}','']
        end_file(pkg,out)
    def combined(v):
        return ('  '+'('*(len(parts)-1)+parts[0]+'.'+v+
                ''.join('.append '+p+'.'+v+')' for p in parts[1:]))
    out=header(*parts)
    out+=[f'namespace {name}',f'def site : Seat := {seat(s)}',
          'def panes := '+' ++ '.join(p+'.panes' for p in parts),'',
          f'def trace : List Mark := {arr(marks)}','',
          f'theorem screen : Accepts {H} site {ref} panes :=',
          '  accepts_of trace (by decide +kernel)','',
          f'theorem board : PivotBoard {H} site {k+1} {len(X[0])} panes :=',combined('board'),'',
          f'end {name}','']
    end_file(name,out)
    return name,X,parts


def keys_at(tag,w,H,d,parts,split,X,Y):
    name=f'Block9c{tag}'
    mods=[]
    for ix,(pkg,vals) in enumerate(zip(parts,split)):
        stage=name+'x'+str(ix)
        mods.append(stage)
        out=header('Booklet',pkg,d)+['set_option maxHeartbeats 60000000','set_option maxRecDepth 38000','',
            f'namespace {stage}', f'def sample := layouts {w} {H} {pkg}.panes {d}.panes','']
        chunks=[]
        for start in range(0,max(len(vals),1),10):
            p=vals[start:start+10]
            seg=f'piece{start}'
            chunks.append(seg)
            out += [f'def {seg} : List ℤ := '+arr(map(str,p)), '',
                   f'private theorem {seg}_eq : ((sample.drop {start}).take {len(p)}).map shortKey={seg} := by',
                   '  decide +kernel','']
        assert chunks
        out += ['def keys := '+' ++ '.join(chunks),'',
                f'theorem test : TagPanel {w} {H} {pkg}.panes {d}.panes keys := by',
                '  change sample.map shortKey=keys','  unfold keys',
                '  exact TagChunks.done ('+'TagChunks.next ('*(len(chunks)-1)+
                'TagChunks.first piece0_eq'+''.join(') '+s+'_eq' for s in chunks[1:])+') (by decide +kernel)',
                '']
        plan=[arr(token(x,y) for y in Y) for x in X[ix*ROWS:(ix+1)*ROWS]]
        out += ['def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(plan)+']','']
        out += bins32('bins',vals,'keys')
        out += [f'theorem data : Booklet {w} {H} {pkg}.panes {d}.panes keys bins {len(vals)} :=',
                '  ⟨test,⟨collision,by decide +kernel⟩,bins_ok,by decide +kernel⟩','',
                f'end {stage}','']
        end_file(stage,out)
    return mods


def frame(j,u,v,records):
    tag=f'{j}p{u}{v}'
    name=f'Cards9c{tag}'
    C,S,_=info(j)
    H=frame_name(j)+'.cells'
    a,X,parts=plate(j,u)
    d,Y,_=plate(j,v)
    ex=exchange(j,u,v)
    w='true' if ex else 'false'
    good=[(i,r) for i,x in enumerate(X) for r,y in enumerate(Y)
          if (not ex or i<=r) and not bump(x,y)]
    print(name,len(X),len(Y),len(good),flush=True)
    keys=[]
    split=[[] for a0 in parts]
    for i,r in good:
        cells=list(C)+X[i]+Y[r]
        q=key(cells)
        assert len(q)==150 and len(set(cells))==75
        val=mixed(cells)
        keys.append(val)
        split[i//ROWS].append(val)
        assert q not in records
        records[q]=[j,i,r,val]
    tests=keys_at(tag,w,H,d,parts,split,X,Y)
    center=frame_name(j)+'.center'
    out=header(a,d,*tests)
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 38000','',
          f'namespace {name}',f'def family := layouts {w} {H} {a}.panes {d}.panes','',
          'def keys := '+' ++ '.join(t+'.keys' for t in tests),'',
          'def bins := '+glue(tests),'',
          f'theorem blocks : Booklet {w} {H} {a}.panes {d}.panes keys bins {len(keys)} :=',
          '  '+combine(tests,'add','data'),'',
          f'theorem valid : TripleStock 9 family :=',
          f'  sound_pivot {w} {center} {a}.board {d}.board',
          '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','',
          f'private theorem invert : CanSwap {w} {H} {a}.panes {d}.panes := by']
    if ex:
        out+=['  intro _',f'  refine ⟨{pose(ex)},by decide +kernel,?_,?_⟩',
              '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel']
    else:
        out+=['  intro h;contradiction']
    out+=['',f'theorem cover : JoinsAt family {H} {a}.site {d}.site branchW branchW :=',
          f'  blocks.cover {a}.screen {d}.screen invert','',
          f'theorem witness : PivotBook family 9 keys bins {len(keys)} := blocks.pivot valid','',
          f'end {name}','']
    end_file(name,out)
    return keys


def generate(write):
    table={}
    keys=[]
    counts=[]
    for j in range(1,5):
        labels=frame(j,0,1,table)
        keys.extend(labels)
        counts.append(len(labels))
    assert counts==[1022,1694,1809,1036]
    assert len(table)==len(set(keys))==len(set(x%(1<<28) for x in keys))==5561
    folder=FOLDER.parent/'data'
    text='center,left,right,short_key,row\n'
    with gzip.open(folder/'trees'/'k9_F-F-2-6-6.bin.gz','rb') as stream:
        for line in range(1,38416):
            q=stream.read(150)
            assert len(q)==150
            if q in table:
                text+=','.join(map(str,table.pop(q)+[line]))+'\n'
        assert not stream.read(1) and not table
    path=folder/'pivot_join.csv'
    if write:
        path.write_text(text,encoding='utf8',newline='\n')
    assert path.read_text(encoding='utf8')==text
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_pivot_frames.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules,',len(keys),'distinct rows and labels')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
