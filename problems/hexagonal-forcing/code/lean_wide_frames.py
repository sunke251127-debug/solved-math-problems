"""Area minimizers at eleven. Recover all archive rows and supply
Lean with locally checked chart, label and nonintersection proofs.
"""
import argparse
from functools import cache
from lean_wide_caps import (info, longarms, cap_name, header, end_file, FOLDER, SAVED)
from lean_wide_centers import module, options
from lean_long_frames import mask, archive, combine
from lean_wing_caps import (turn, bump, pose, closed, port, points, arr, seat)
from lean_catalogue8 import match, map_S, transforms, angular
from lean_joint_frames import token
from catalogue import key, restore
from lattice import canon

ROWS=3


def mixed(S):
    n=len(S)
    X,Y=map(sum,zip(*S))
    a=b=0
    for x,y in S:
        x,y=n*x-X,n*y-Y
        u=x*x*x-3*x*y*y-y*y*y
        v=3*x*y*(x+y)
        a+=2*u+v
        b+=v
    return (angular(S)+a*a+3*b*b)%2147483647


@cache
def exchange(j,u,v):
    c,S=info(j)
    a,b=S[u],S[v]
    g=[f for f in transforms(c,set(c)) if match(a,b,f) and match(b,a,f)]
    assert len(g)<=1
    return g[0] if g else None


@cache
def plate(j,t):
    k=3
    name=f'Plate11c{j}p{t}'
    C,S=info(j)
    H=f'best3_{j}'
    s=S[t]
    ref='addW'
    rem=[p for p in C if p not in port(*s)]
    L=longarms(k)
    hit=[bump(rem,turn(x,s)) for x in L]
    chosen=[i for i,r in enumerate(hit) if not r]
    for u,v in options(j):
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
        out=header('LongBoard',module(j),*sorted({cap_name(k,d) for d in ids}))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{a+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[a:a+n]))+']','']
        for cost,fact,letter in [('DeepPins','limb','j')]:
            p=cost+'.nil site '+str(k+1)
            for i,f in reversed(list(enumerate(ids,a))):
                x=X[i]
                p=(f'{cost}.add (s:=site) (X:={ref}row{f}) ({letter}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    ReachWx{f}.{fact} (\n    {p})')
            out += [f'theorem {fact} : {cost} site {k+1} panes :=','  '+p,'']
        out += [f'theorem board : DeepBoard {H} site {k+1} {len(X[0])} panes := by',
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
          f'theorem board : DeepBoard {H} site {k+1} {len(X[0])} panes :=',combined('board'),'',
          f'end {name}','']
    end_file(name,out)
    return name,X,parts


def leaves(keys,high=28,low=22):
    if high==low: return '['+','.join(map(str,keys))+']'
    a=1<<(high-1)
    return '('+leaves([x for x in keys if x&a],high-1,low)+','+leaves([x for x in keys if not(x&a)],high-1,low)+')'

def bins32(name,keys,first="v",high=28,low=22):
    d=high-low
    return [f'def {name} : Buck {d} := '+leaves(keys,high,low),'',
      f'theorem {name}_ok : Buck.split {low} {d} {first}={name} := by',
      '  decide +kernel', '']

def glue(parts):
    v=parts[0]+'.bins'
    for q in parts[1:]:
        v=f'(Buck.join 6 {v} {q}.bins)'
    return v


def keys_at(tag,w,H,d,parts,split,X,Y):
    name=f'Strip11c{tag}'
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
    name=f'Grid11c{tag}'
    C,S=info(j)
    H=f'best3_{j}'
    a,X,parts=plate(j,u)
    d,Y,_=plate(j,v)
    ex=exchange(j,u,v)
    w='true' if ex else 'false'
    good=[(i,r) for i,x in enumerate(X) for r,y in enumerate(Y)
          if (not ex or i<=r) and not bump(x,y)]
    print(name,len(X),len(Y),len(good),flush=True)
    file,idx=archive(11)
    keys=[]
    split=[[] for a0 in parts]
    for i,r in good:
        cells=list(C)+X[i]+Y[r]
        q=key(cells)
        assert canon(cells)==canon(restore(q))
        val=mixed(cells)
        keys.append(val)
        split[i//ROWS].append(val)
        records.append((j,u,v,i,r,file,idx[q],val))
    tests=keys_at(tag,w,H,d,parts,split,X,Y)
    center=f'{module(j)}.center{u}{v}'
    out=header(a,d,*tests)
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 38000','',
          f'namespace {name}',f'def family := layouts {w} {H} {a}.panes {d}.panes','',
          'def keys := '+' ++ '.join(t+'.keys' for t in tests),'',
          'def bins := '+glue(tests),'',
          f'theorem blocks : Booklet {w} {H} {a}.panes {d}.panes keys bins {len(keys)} :=',
          '  '+combine(tests,'add','data'),'',
          f'theorem valid : SoundStock 11 family :=',
          f'  sound_long {w} {center} {a}.board {d}.board',
          '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','',
          f'private theorem invert : CanSwap {w} {H} {a}.panes {d}.panes := by']
    if ex:
        out+=['  intro _',f'  refine ⟨{pose(ex)},by decide +kernel,?_,?_⟩',
              '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel']
    else:
        out+=['  intro h;contradiction']
    out+=['',f'theorem cover : JoinsAt family {H} {a}.site {d}.site addW addW :=',
          f'  blocks.cover {a}.screen {d}.screen invert','',
          f'theorem witness : LabelBook family keys bins {len(keys)} := blocks.book valid','',
          f'end {name}','']
    end_file(name,out)
    return keys


def generate(write):
    table=[]
    keys=[]
    for j in (0,1,3):
        for u,v in options(j):
            keys.extend(frame(j,u,v,table))
    assert len(keys)==len(set(keys))==len(set(x%(1<<28) for x in keys))==35561
    assert sorted(r[6] for r in table)==list(range(1,35562))
    csv='center,first_slot,second_slot,left,right,file,row,short_key\n'
    csv+=''.join(','.join(map(str,r))+'\n' for r in table)
    path=FOLDER.parent/'data'/'wide_join.csv'
    if write:
        path.write_text(csv,encoding='utf8',newline='\n')
    assert path.read_text(encoding='utf8')==csv
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_wide_frames.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules,',len(keys),'distinct rows and labels')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
