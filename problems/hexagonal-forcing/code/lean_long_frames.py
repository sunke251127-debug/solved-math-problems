"""Reconstruct and formally distinguish the joint optima of orders 11 and 12.
The old coordinate files serve only as cross references.
"""
import argparse
import gzip
from functools import cache
from lean_long_caps import (info, longarms, cap_name, header, end_file, FOLDER, SAVED)
from lean_long_centers import PAIRS, module
from lean_wing_caps import (turn, bump, pose, closed, port, points, arr, seat)
from lean_catalogue8 import match, map_S, transforms, angular
from lean_joint_frames import token
from catalogue import key, restore
from lattice import canon


def mask(cells):
    # Same map as Grow.field. A collision requires a separate witness.
    return hex(sum(1<<z for z in {max(0,x+24)+48*max(0,y+24) for x,y in cells}))


@cache
def exchange(z,j,u,v):
    c,S,_=info(z,j)
    a,b=S[u],S[v]
    g=[f for f in transforms(c,set(c)) if match(a,b,f) and match(b,a,f)]
    assert len(g)==int((z,j,u,v)!=(4,2,0,2))
    return g[0] if g else None


@cache
def plate(z,j,t,k):
    name=f'Bench{z}{j}p{t}k{k}'
    C,S,_=info(z,j)
    H=f'best{z}_{j}'
    s=S[t]
    ref=f'addL{k}'
    rem=[p for p in C if p not in port(*s)]
    L=longarms(k)
    hit=[bump(rem,turn(x,s)) for x in L]
    chosen=[i for i,r in enumerate(hit) if not r]
    for u,v in PAIRS[z,j]:
        if t==v and exchange(z,j,u,v):
            goal=[map_S(x,exchange(z,j,u,v)) for x in plate(z,j,u,3)[1]]
            chosen.sort(key=lambda i:goal.index(set(turn(L[i],s))))
    X=[turn(L[i],s) for i in chosen]
    marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
    n=4 if t<2 else 5
    parts=[]
    for a in range(0,len(chosen),n):
        ids=chosen[a:a+n]
        pkg=name+'x'+str(a)
        parts.append(pkg)
        out=header('LongBoard',module(z,j),*sorted({cap_name(k,d) for d in ids}))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{a+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[a:a+n]))+']','']
        for cost,fact,letter in [('DeepPins','limb','j'),('DeepMass','volume','i')]:
            p=cost+'.nil site '+str(k+1)
            for i,f in reversed(list(enumerate(ids,a))):
                x=X[i]
                p=(f'{cost}.add (s:=site) (X:={ref}row{f}) ({letter}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    Reach{k}x{f}.{fact} (\n    {p})')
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
          f'theorem volume : DeepMass site {k+1} panes :=',combined('volume'),'',
          f'theorem board : DeepBoard {H} site {k+1} {len(X[0])} panes :=',combined('board'),'',
          f'end {name}','']
    end_file(name,out)
    return name,X,parts


def keys_at(tag,w,H,d,rows):
    name=f'Imprint{tag}'
    mods=[]
    for pkg,vals in rows:
        stage=name+'x'+str(len(mods))
        mods.append(stage)
        out=header('LongBlocks',pkg,d)+[f'namespace {stage}',
            f'def sample := layouts {w} {H} {pkg}.panes {d}.panes','']
        chunks=[]
        for start in range(0,max(len(vals),1),12):
            p=vals[start:start+12]
            seg=f'piece{start}'
            chunks.append(seg)
            out += [f'def {seg} : List ℤ := '+arr(map(str,p)), '',
                   f'private theorem {seg}_eq : ((sample.drop {start}).take {len(p)}).map localKey={seg} := by',
                   '  decide +kernel','']
        assert chunks
        out += ['def keys := '+' ++ '.join(chunks),'',
                f'theorem test : BlockKeys {w} {H} {pkg}.panes {d}.panes keys := by',
                '  change sample.map localKey=keys','  unfold keys',
                '  exact KeyChunks.done ('+'KeyChunks.next ('*(len(chunks)-1)+
                'KeyChunks.first piece0_eq'+''.join(') '+s+'_eq' for s in chunks[1:])+') (by decide +kernel)',
                '',f'end {stage}','']
        end_file(stage,out)
    return mods


def combine(names, op, fact):
    return ('('*(len(names)-1)+names[0]+'.'+fact+
         ''.join('.'+op+' '+n+'.'+fact+')' for n in names[1:]))


@cache
def archive(n):
    pattern='6-6-6' if n==11 else '6-6-8'
    file=FOLDER.parent/'data'/'trees'/f'k{n}_F-F-{pattern}.bin.gz'
    width=2*(92+9*(n-11))
    data=gzip.open(file,'rb').read()
    assert len(data)%width==0
    return file.name,{data[i:i+width]:i//width+1 for i in range(0,len(data),width)}


def frame(z,j,u,v,k,records):
    tag=f'{z}{j}{u}{v}x{k}'
    name=f'Span{tag}'
    n=z+k+5
    C,S,_=info(z,j)
    H=f'best{z}_{j}'
    a,X,parts=plate(z,j,u,k)
    d,Y,_=plate(z,j,v,3)
    ex=exchange(z,j,u,v) if k==3 else None
    w='true' if ex else 'false'
    good=[(i,r) for i,x in enumerate(X) for r,y in enumerate(Y)
          if (not ex or i<=r) and not bump(x,y)]
    print(name,len(X),len(Y),len(good),flush=True)
    file,idx=archive(n)
    keys=[]
    split=[[] for a0 in parts]
    for i,r in good:
        cells=list(C)+X[i]+Y[r]
        q=key(cells)
        assert canon(cells)==canon(restore(q))
        val=angular(cells)
        keys.append(val)
        split[i//4].append(val)
        records.append((n,z,j,u,v,k,i,r,file,idx[q],val))
    tests=keys_at(tag,w,H,d,list(zip(parts,split)))
    center=f'{module(z,j)}.center{u}{v}'
    mass=f'{module(z,j)}.mass{u}{v}'
    out=header(a,d,*tests)
    out += ['set_option maxHeartbeats 40000000','set_option maxRecDepth 28000','',
            f'namespace {name}',f'def family := layouts {w} {H} {a}.panes {d}.panes','',
            f'theorem valid : SoundStock {n} family :=',
            f'  sound_long {w} {center} {a}.board {d}.board',
            '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','',
            f'theorem volume : Less {5452*2**n} family :=',
            f'  volume_long {w} {center} {a}.board {d}.board',
            f'    {mass} {a}.volume {d}.volume','']
    plan=[arr(token(x,y) for y in Y) for x in X]
    out += ['def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(plan)+']','',
            f'private theorem screen : certified {a}.panes {d}.panes collision=true := by decide +kernel','',
            f'private theorem invert : CanSwap {w} {H} {a}.panes {d}.panes := by']
    if ex:
        out+=['  intro _',f'  refine ⟨{pose(ex)},by decide +kernel,?_,?_⟩',
              '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel']
    else:
        out+=['  intro h;contradiction']
    out+=['',f'theorem cover : JoinsAt family {H} {a}.site {d}.site addL{k} addL3 :=',
          f'  JoinsAt.of_matrix {a}.screen {d}.screen screen invert','',
          'def keys := '+' ++ '.join(t+'.keys' for t in tests),'',
          f'theorem test : IdentifiesList family keys {n} :=',
          '  ('+combine(tests,'add','test')+').make valid','',
          f'theorem size : keys.length={len(keys)} := by decide +kernel','',
          f'end {name}','']
    end_file(name,out)
    return keys


def generate(write):
    table=[]
    keys={}
    for z,j in PAIRS:
        for u,v in PAIRS[z,j]:
            for k in ([3,4] if z==3 else [3]):
                keys.setdefault(z+k+5,[]).extend(frame(z,j,u,v,k,table))
    for n,total in [(11,651),(12,5592)]:
        assert len(keys[n])==len(set(keys[n]))==total
        print(n,'keys',total,'distinct residues',len({v%2147483647 for v in keys[n]}))
    assert len({(r[8],r[9]) for r in table})==len(table)
    csv='k,center_price,center_index,first_slot,second_slot,left_price,left,right,file,row,angular_key\n'
    csv+=''.join(','.join(map(str,r))+'\n' for r in table)
    path=FOLDER.parent/'data'/'long_join.csv'
    if write:
        path.write_text(csv,encoding='utf8',newline='\n')
    assert path.read_text(encoding='utf8')==csv
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_long_frames.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules,',len(table),'joint optima')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
