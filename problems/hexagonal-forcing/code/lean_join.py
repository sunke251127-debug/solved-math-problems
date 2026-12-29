"""Regenerate the finite attachment certificates, using only the archived
coordinate lists for the positive comparisons. Lean checks every case."""
from lean_leaves import plans, ring, real_cells
from lean_five import points, seat, SAVED, FOLDER, end_file, file_start, arr
from splice import bridges, transform, O, port
from terminal import closed
from lattice import canon
from itertools import product
from functools import cache
import argparse

def start(pkg):
    return [s.replace('lean_five.py','lean_join.py') for s in file_start(pkg)]

front=frozenset({(1,0),(0,1)})

def rooms():
    return [(sorted(T), (j[0].p,j[0].i)) for T,j in bridges(2)]

def roomproof():
    rows=rooms()
    out=start('BridgePlan')
    out+=['def bridges : List Link := ['+',\n  '.join('⟨'+points(T)+','+seat(w)+'⟩' for T,w in rows)+']','',
    'theorem room_table : (allLinks.all fun L => bridges.any fun R =>',
    '    decide (L.side=R.side) && same L.room R.room)=true := by decide +kernel','',
    'theorem lookup_room {L : Link} (h : L ∈ allLinks) :',
    '    ∃ R ∈ bridges, L.room.toFinset=R.room.toFinset ∧ L.side=R.side := by',
    '  obtain ⟨R,m,y⟩ := List.any_eq_true.mp (List.all_eq_true.mp room_table L h)',
    '  obtain ⟨x,z⟩ := Bool.and_eq_true_iff.mp y',
    '  exact ⟨R,m,same_iff.mp z,of_decide_eq_true x⟩','']
    end_file('BridgeTable',out)

from lean_shapes import rotate, transforms, pose

def moved(P, g):
    (x,y),d,f=g
    a,b=rotate(P,d,f)
    return (a+x,b+y)

def turn(X,s):
    return [moved(p, (*s,False)) for p in X]

def bump(X,Y):
    for j,q in enumerate(Y):
        touch=closed([q])
        for i,p in enumerate(X):
            if p in touch:
                return f'.block {i} {j}'

@cache
def bodies(k):
    if k==2:
        return [[(0,0),(-1,0),(0,-1)]]
    return list(map(list,plans(k)[0]))

def records(label, xs):
    return [f'def {label}row{i} : List Pt := {points(x)}' for i,x in enumerate(xs)]+[
        f'def {label} : Stock := '+arr(f'{label}row{i}' for i in range(len(xs))),'']

@cache
def tails(k):
    Y,codes=extend_rooms(bodies(k))
    assert len(Y)=={2:10,6:60}[k]
    return Y,codes

def extend_rooms(bodies_here):
    Y=[]
    codes=[]
    for T,s in rooms():
        row=[]
        for X in bodies_here:
            R=turn(X,s)
            mark=bump([p for p in R if p!=s[0]],[O]+T)
            if mark is None:
                mark=f'.save {len(Y)}'
                Z=R+[p for p in T if p not in front]
                assert len(set(Z))==len(Z) and O not in closed(Z)
                Y.append(Z)
            row.append(mark)
        codes.append(arr(row))
    return Y,codes

def tailproof(k):
    modules='TailCheck' if k==2 else 'TailCheck\nimport Leaves6'
    emit_tails(k,*tails(k),modules)

def emit_tails(k,Y,C,modules):
    out=start(modules)
    out+=records(f'add{k}',Y)
    out+=[f'def add{k}codes : List (List Mark) := [','  '+',\n  '.join(C)+']','',
          f'theorem add{k}_checked : TailList branch{k} add{k} :=',
          f'  tails_of_review (K:=add{k}codes) (by decide +kernel)','']
    end_file('Tails'+str(k),out)

from lean_banks import rows

@cache
def lookup(k):
    return {canon(Y):(i,list(Y)) for i,(_,_,Y) in enumerate(rows(k))}

def check_cell(k,H,X,Y,matches,*,gallery=None):
    refused=bump(X,Y)
    if refused:
        return refused
    S=list(H)+list(X)+list(Y)
    assert len(S)==len(set(S))
    idx,T=(lookup(k) if gallery is None else gallery)[canon(S)]
    g=next(transforms(S,set(T)))
    V=[moved(p,g) for p in S]
    f=arr(str(T.index(p)) for p in V)
    b=arr(str(V.index(p)) for p in T)
    matches.append(idx)
    return f'.land {idx} {pose(g)} {f} {b}'

def matrix(k,label,loads,hn,H,sname,S,rname,R,*,gallery=None):
    matches=[]
    tests=[]
    for i,X in enumerate(S):
        out=start(loads)
        codes=[check_cell(k,H,X,Y,matches,gallery=gallery) for Y in R]
        name=label+'Row'+str(i)
        out+=[f'def {name}plan : List MatchCase := [','  '+',\n  '.join(codes)+']','',
              f'theorem {name}pass : OnStock (PairTest (stock bank{k}) {hn} {sname}row{i}) {rname} :=',
              f'  row_of_check (l:={name}plan) (by decide +kernel)','']
        end_file(name,out)
        tests.append(name)
    out=start('\nimport '.join(tests))
    expr='OnStock.nil _'
    for n in reversed(tests):
        expr=f'OnStock.cons {n}pass (\n    {expr})'
    out+=[f'theorem {label}pass : FitMatrix (stock bank{k}) {hn} {sname} {rname} :=',
        '  '+expr,'']
    end_file(label,out)
    print(label,len(S),'x',len(R),len(matches),'survivors',len(set(matches)),'classes')
    return matches

def pairproof():
    tests=matrix(5,'Pair56','Pairs\nimport Leaves5\nimport Tails6\nimport Bank5Data',
        'basePair',[(1,0),(0,1)],'branch5',bodies(5),'add6',tails(6)[0])
    assert len(tests)==118 and set(tests)==set(range(29,88))

Core=[(0,0)]
Strip=ring(Core)[::3]
Posts=dict(A=Strip[0],B=Strip[2],C=Strip[3])
Hub=sorted(real_cells(Core,Strip))

def at_post(k,letter):
    data,marks=place_at(tails(k)[0],letter)
    assert len(data)=={2:6,6:13}[k]
    return data,marks

def place_at(choices,letter):
    s=Posts[letter]
    rest=sorted(set(Hub)-port(*s))
    # Use the same order as Seat.model for the conflict indices.
    from lean_leaves import models
    R=[p for p in models(Core,Strip) if p in rest]
    assert sorted(R)==rest
    data=[]
    marks=[]
    for X in choices:
        V=turn(X,s)
        b=bump(R,V)
        if not b:
            b=f'.save {len(data)}'
            data.append(V)
        marks.append(b)
    return data,marks

def hubproof():
    data={}
    for k,letter in [(2,'A'),(6,'A'),(6,'B'),(6,'C')]:
        Y,M=at_post(k,letter)
        label=f'side{k}{letter}'
        data[label]=Y
        out=start(f'HubSelect\nimport Tails{k}')+records(label,Y)
        out+=[f'def {label}code : List Mark := '+arr(M),'',
              f'theorem {label}_pass : PostTest post{letter} add{k} {label} :=',
              f'  post_of_review (K:={label}code) (by decide +kernel)','']
        end_file('Post'+str(k)+letter,out)
    for k,q in [(5,2),(7,6)]:
        tests=[]
        for b in ('B','C'):
            label=f'Fork{k}{b}'
            s,r=f'side{q}A','side6'+b
            deps=f'Pairs\nimport Post{q}A\nimport Post6{b}\nimport Bank{k}Data'
            # H is presented first, as in Seat.model.
            from lean_leaves import models
            tests+=matrix(k,label,deps,'hubCells',models(Core,Strip),s,data[s],r,data[r])
        assert (len(tests),set(tests))=={5:(144,set(range(88,232))),7:(310,set(range(167)))}[k]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    roomproof()
    tailproof(2)
    tailproof(6)
    pairproof()
    hubproof()
    for name,body in SAVED.items():
        path=FOLDER/(name+'.lean')
        if args.write:
            path.write_text(body,encoding='utf-8',newline='\n')
        elif path.read_text(encoding='utf-8')!=body:
            raise ValueError(path)
    print('Checked',len(SAVED),'attachment certificate files')

if __name__=='__main__':
    main()
