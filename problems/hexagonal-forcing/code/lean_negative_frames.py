"""Cross-check all order-ten negative-incidence classes against the archive
by streaming the rows after the independent geometric construction.
"""
import argparse
import gzip
from functools import cache
from lean_pivots import info, frame_name, header, end_file, FOLDER, SAVED
from lean_negative_arms import names, sides
from lean_wide_frames import mixed, bins32, glue
from lean_long_frames import mask, combine
from lean_wing_caps import turn, bump, closed, port, points, arr, seat
from lean_joint_frames import token
from catalogue import key

ROWS=3
ARCS=[(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]


def tray(j,t,long):
    return f'Tray10c{j}p{t}'+('y' if long else 'x')


@cache
def plate(j,t,long):
    name=tray(j,t,long)
    C,S=info(j)[:2]
    H=frame_name(j)+'.cells'
    s=S[t]
    ref,stem=names(long)
    rem=[p for p in C if p not in port(*s)]
    L=sides(long)
    hit=[bump(rem,turn(x,s)) for x in L]
    chosen=[i for i,r in enumerate(hit) if not r]
    X=[turn(L[i],s) for i in chosen]
    marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
    parts=[]
    charge='6 7' if long else '3 2'
    for a in range(0,len(chosen),ROWS):
        ids=chosen[a:a+ROWS]
        pkg=name+'x'+str(a)
        parts.append(pkg)
        out=header('DuoBoard',frame_name(j),*sorted({stem+str(d) for d in ids}))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{a+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[a:a+ROWS]))+']','']
        todo=[('PricedPins','limb',' '+charge)]
        if long:
            todo.append(('SideSignals','signs',''))
        for cls,fact,budget in todo:
            p=cls+'.nil site'+budget
            for i,f in reversed(list(enumerate(ids,a))):
                x=X[i]
                p=(f'{cls}.add (s:=site) (X:={ref}row{f}) (j:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    {stem}{f}.{fact} (\n    {p})')
            out += [f'theorem {fact} : {cls} site{budget} panes :=','  '+p,'']
        out += [f'theorem board : PricedBoard {H} site {charge} {len(X[0])} panes := by',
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
          f'theorem board : PricedBoard {H} site {charge} {len(X[0])} panes :=',combined('board'),'']
    if long:
        out+=['theorem signs : SideSignals site panes :=',combined('signs'),'']
    out+=[f'end {name}','']
    end_file(name,out)
    return name,X,parts


def keys_at(tag,w,H,d,parts,split,X,Y):
    name=f'Block10c{tag}'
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
    name=f'Cards10c{tag}'
    C,S,_=info(j)
    H=frame_name(j)+'.cells'
    a,X,parts=plate(j,u,False)
    d,Y,_=plate(j,v,True)
    w='false'
    good=[(i,r) for i,x in enumerate(X) for r,y in enumerate(Y)
          if not bump(x,y)]
    print(name,len(X),len(Y),len(good),flush=True)
    keys=[]
    split=[[] for a0 in parts]
    for i,r in good:
        cells=list(C)+X[i]+Y[r]
        q=key(cells)
        assert len(q)==168 and len(set(cells))==84
        val=mixed(cells)
        keys.append(val)
        split[i//ROWS].append(val)
        assert q not in records
        records[q]=[j,u,i,r,val]
    tests=keys_at(tag,w,H,d,parts,split,X,Y)
    center=frame_name(j)+'.center'+('.switch' if u else '')
    out=header(a,d,*tests)
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 38000','',
          f'namespace {name}',f'def family := layouts {w} {H} {a}.panes {d}.panes','',
          'def keys := '+' ++ '.join(t+'.keys' for t in tests),'',
          'def bins := '+glue(tests),'',
          f'theorem blocks : Booklet {w} {H} {a}.panes {d}.panes keys bins {len(keys)} :=',
          '  '+combine(tests,'add','data'),'',
          f'theorem valid : NegativeStock family :=',
          f'  sound_negative {center} {a}.board {d}.board {d}.signs',
          '    (by decide +kernel) (by decide +kernel)','',
          f'private theorem invert : CanSwap false {H} {a}.panes {d}.panes := by',
          '  intro h;contradiction','',
          f'theorem cover : JoinsAt family {H} {a}.site {d}.site branch6 branchY :=',
          f'  blocks.cover {a}.screen {d}.screen invert','',
          f'theorem witness : NegativeBook family keys bins {len(keys)} := blocks.negative valid','',
          f'end {name}','']
    end_file(name,out)
    return keys


def generate(write):
    table={}
    keys=[]
    counts=[]
    for j,u in ARCS:
        labels=frame(j,u,1-u,table)
        keys.extend(labels)
        counts.append(len(labels))
    assert counts==[420,394,228,320,322,180,86]
    assert len(table)==len(set(keys))==len(set(x%(1<<28) for x in keys))==1950
    folder=FOLDER.parent/'data'
    text='center,short_site,short_index,long_index,short_key,row\n'
    with gzip.open(folder/'trees'/'k10_F-2-6-6-6.bin.gz','rb') as stream:
        for line in range(1,817173):
            q=stream.read(168)
            assert len(q)==168
            if q in table:
                text+=','.join(map(str,table.pop(q)+[line]))+'\n'
        assert not stream.read(1) and not table
    path=folder/'negative_join.csv'
    if write:
        path.write_text(text,encoding='utf8',newline='\n')
    assert path.read_text(encoding='utf8')==text
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_negative_frames.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules,',len(keys),'distinct rows and labels')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
