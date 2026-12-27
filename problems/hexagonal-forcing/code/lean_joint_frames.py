"""All two-wing assemblies for joint minima at nine and ten.

Coordinates are pulled independently from the two marked tile menus and the
list of legal connections. The binary archive is used only for a crosswalk.
"""
import argparse
import gzip
from functools import cache
from lean_wing_caps import (Posts, turn, bump, pose, closed, mask, port, points, arr, seat,
                            cap_name, wings, header, end_file, FOLDER, SAVED)
from lean_catalogue8 import Hub, match, map_S, transforms, angular, emit_keys
from catalogue import key, restore
from lattice import canon

PATTERNS=[(5,3),(4,4),(6,3),(5,4)]


@cache
def symmetric(letter):
    a,b=Posts['A'],Posts[letter]
    g,=[g for g in transforms(Hub,set(Hub)) if match(a,b,g) and match(b,a,g)]
    return g


@cache
def plate(k,t):
    name=f'Plate{k}{t}'
    s=Posts[t]
    ref=f'addJ{2*k}'
    rem=[p for p in Hub if p not in port(*s)]
    L=wings(k)
    hit=[bump(rem,turn(x,s)) for x in L]
    chosen=[i for i,r in enumerate(hit) if not r]
    if k==4 and t!='A':
        goal=[map_S(x,symmetric(t)) for x in plate(4,'A')[1]]
        chosen.sort(key=lambda i:goal.index(set(turn(L[i],s))))
    X=[turn(L[i],s) for i in chosen]
    marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
    n=8 if k>=5 else 10
    parts=[]
    for a in range(0,len(chosen),n):
        ids=chosen[a:a+n]
        pkg=name+'x'+str(a)
        parts.append(pkg)
        out=header('PlateJoin',*sorted({cap_name(k,j) for j in ids}))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{a+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[a:a+n]))+']','']
        for cost,fact,letter in [('BoardLimbs','limb','j'),('BoardCaps','volume','i')]:
            p=cost+'.nil site '+str(k)
            for i,j in reversed(list(enumerate(ids,a))):
                x=X[i]
                p=(f'{cost}.add (s:=site) (X:={ref}row{j}) ({letter}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    Cap{k}x{j}.{fact} (\n    {p})')
            out += [f'theorem {fact} : {cost} site {k} panes :=','  '+p,'']
        out += [f'theorem board : Board hubCells site {k} {len(X[0])} panes := by',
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
          f'theorem screen : Accepts hubCells site {ref} panes :=',
          '  accepts_of trace (by decide +kernel)','',
          f'theorem volume : BoardCaps site {k} panes :=',combined('volume'),'',
          f'theorem board : Board hubCells site {k} {len(X[0])} panes :=',combined('board'),'',
          f'end {name}','']
    end_file(name,out)
    return name,X


def token(x,y):
    d=bump(x,y)
    return '('+','.join(d.split()[1:])+')' if d else '(0,0)'


@cache
def refmap(k,l):
    path=FOLDER.parent/'data'/'trees'/f'k{k+l+1}_F-{2*l}-{2*k}.bin.gz'
    data=gzip.open(path,'rb').read()
    width=2*(13+9*(k+l)-10)
    assert len(data)%width==0
    index={data[i:i+width]:i//width+1 for i in range(0,len(data),width)}
    assert len(index)*width==len(data)
    return path.name,index

def frame(k,l,t,records):
    name=f'Case{k}{l}{t}'
    a,X=plate(k,'A')
    d,Y=plate(l,t)
    w='true' if k==l else 'false'
    z=20 if t=='B' else 21
    m=1 if t=='B' else 0
    out=header('Post13',a,d)
    out += ['namespace '+name,'',
            f'def family := layouts {w} hubCells {a}.panes {d}.panes','',
            f'theorem valid : SoundStock {k+l+1} family :=',
            f'  sound_layout {w} VaultH.center{z} {a}.board {d}.board',
            '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','',
            f'theorem volume : Less {420*2**(k+l)} family :=',
            f'  volume_layout {w} VaultH.center{z} {a}.board {d}.board',
            f'    VaultH.mass{m} {a}.volume {d}.volume','']
    plan=[arr(token(x,y) for y in Y) for x in X]
    out += ['def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(plan)+']','',
            f'theorem screen : certified {a}.panes {d}.panes collision=true := by decide +kernel','',
            f'theorem invert : CanSwap {w} hubCells {a}.panes {d}.panes := by']
    if k==l:
        out+=['  intro _',f'  refine ⟨{pose(symmetric(t))},by decide +kernel,?_,?_⟩',
              '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel']
    else:
        out+=['  intro h;contradiction']
    out+=['',f'theorem cover : JoinsAt family hubCells postA post{t} addJ{2*k} addJ{2*l} :=',
          f'  JoinsAt.of_matrix {a}.screen {d}.screen screen invert','',f'end {name}','']
    end_file(name,out)
    allpairs=[(i,j) for i,x in enumerate(X) for j,y in enumerate(Y) if not bump(x,y)]
    good=[(i,j) for i,j in allpairs if k!=l or i<=j]
    print(name,'raw',len(allpairs),'classes',len(good),flush=True)
    file,archive=refmap(k,l)
    keys=[]
    for i,j in good:
        cells=Hub+X[i]+Y[j]
        q=key(cells)
        assert canon(cells)==canon(restore(q))
        val=angular(cells)
        keys.append(val)
        records.append((k+l+1,k-3,l-3,t,i,j,file,archive[q],val))
    emit_keys(f'Marks{k}{l}{t}',name,f'Wing{k}{l}{t}',keys,k+l+1)
    return keys

def generate(write):
    table=[]
    keys={}
    for k,l in PATTERNS:
        for t in 'BC':
            keys.setdefault(k+l+1,[]).extend(frame(k,l,t,table))
    assert len(keys[9])==len(set(keys[9]))==364
    assert len(keys[10])==len(set(keys[10]))==1428
    assert len({(r[6],r[7]) for r in table})==len(table)
    csv='k,d,e,second_post,west,east,file,row,angular_key\n'
    csv+=''.join(','.join(map(str,r))+'\n' for r in table)
    path=FOLDER.parent/'data'/'wing_join.csv'
    if write:
        path.write_text(csv,encoding='utf8',newline='\n')
    assert path.read_text(encoding='utf8')==csv
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_joint_frames.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules;',len(table),'independently reconstructed joint classes')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
