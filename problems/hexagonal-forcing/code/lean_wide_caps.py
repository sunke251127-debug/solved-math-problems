"""Area optima at eleven. Extend every admissible six-end leaf by a hub.
Check the conditional pin inequality for each surviving branch.
"""
from lean_long_caps import (Hub, Posts, port, turn, bump, O, front, transform, extend_rooms,
    usable_ids, cache, header, records, end_file, shelling, tables, nodes, opt_order,
    mesh_body, points, row, SAVED, FOLDER, pose, arr)
import argparse
from lean_wing_caps import sets,atlas,levels,states,transforms,near
@cache
def ends():return sets()[6]

@cache
def branches(k=3):
    start=Posts['A']
    out=[]
    for j in ['B','C']:
        post=Posts[j]
        for i,Z in enumerate(ends()):
            cells=turn(Z,post)
            if bump([p for p in Hub if p not in port(*post)],cells):
                continue
            for f in (False,True):
                side=set(Hub+cells)-port(*start)
                out.append((tuple(sorted(transform(side,*start,O,0,f))),j,i,f))
    return sorted(out)

@cache
def longarms(k=3):
    return extend_rooms([r[0] for r in branches()])[0]

@cache
def allbases():
 return sum(atlas(levels(),3)[0],[])

@cache
def rawports(j):
 C=allbases()[j]
 P,order,_,_=tables(C)[2]
 sites=[]
 for i,a in enumerate(order):
    if a not in P.terminals: continue
    u,v=P.inter[a]
    p,=near(u)&near(v)&set(C)
    d=next(d for d in range(6) if port(p,d)=={u,v})
    s=p,d
    mask=1<<a
    fixed=min((z&~mask).bit_count() for f,z in states(P) if bool(f&mask)!=(a in P.sources))
    low=min((z&~mask).bit_count() for f,z in states(P))
    sites.append((s,i,a,a in P.sources,usable_ids(C,s,longarms()),fixed,low))
 return sites


@cache
def info(j):
    return allbases()[j],[s for s,i,a,x,X,f,l in rawports(j) if f>=3]

@cache
def needed():
    return sorted({r for j in (0,1,3) for C,S in [info(j)] for s in S
                   for r in usable_ids(C,s,longarms())})

def sides(k):
    return [r[0] for r in branches(k)]


def arm(k,j,X):
    sx=2-min(x for x,y in X+list(front))
    sy=2-min(y for x,y in X+list(front))
    T=shelling({(x+sx,y+sy) for x,y in set(X)|front})
    S=[(x-sx,y-sy) for x,y in T]
    sizes,fields,view=tables(T)
    _,_,m,_,_=sizes
    P,order,up,down=view
    a,=[i for i in P.terminals if {(x+sx,y+sy) for x,y in front}<=P.inter[i]]
    i=order.index(a)
    assert a not in P.sources and not up[i]
    full=(1<<m)-1
    part=full^(1<<i)
    F,U=nodes(*view,start=(full,part),choose_order=opt_order)
    assert not any(F[:k+1]), (j,F)
    name=f'ReachWx{j}'
    text=mesh_body(name,sizes,fields,(sx,sy))
    ref=f'addWrow{j}'
    text+=f'def cells : List Pt := {points(S)}\n'
    text+=f'def pinTable : List (Row {m}) := [\n  '+',\n  '.join(map(row,U))+']\n'

    text+=f"""
private theorem shell : mesh.Correct := by
  unfold Layout.Correct
  decide +kernel

private theorem data_ok : mesh.CenterTable cells order nextStep := by
  refine mesh.center_table order nextStep (by decide) ?_ shell ?_ ?_ ?_
  · unfold Layout.lists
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

theorem limb : BranchCredit basePair.toFinset {ref}.toFinset true {k+1} := by
  apply mesh.credit_check (S:=basePair) (X:={ref}) {i} false order nextStep pinTable cells
    (by decide) data_ok.layout shell data_ok.good data_ok.law data_ok.paths
  · unfold simple
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end {name}
"""
    return text

def cap_name(k,j):
    return f'Ray11x{j}'

def caps(k,j):
    out=header('LongRows','TailsW')
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 30000','']
    out.append(arm(k,j,longarms(k)[j]))
    end_file(cap_name(k,j),out)


def tails_long(k):
    label='W'
    Y,C=extend_rooms(sides(k))
    assert Y==longarms(k)
    out=header('TailCheck')
    out+=records(f'branch{label}',sides(k))
    out+=records(f'add{label}',Y)
    end_file('Tails'+label,out)
    out=header('Tails'+label)
    out+=['set_option maxHeartbeats 100000000','set_option maxRecDepth 26000']
    out+=[f'def add{label}codes : List (List Mark) := [','  '+',\n  '.join(C)+']','',
          f'theorem add{label}_checked : TailList branch{label} add{label} :=',
          f'  tails_of_review (K:=add{label}codes) (by decide +kernel)','']
    end_file('Review'+label,out)



def spurs(k):
    out=header('SpurFit','Tails6','TailsW')
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 30000','']
    positions={(j,i,f):r for r,(_,j,i,f) in enumerate(branches(k))}
    g,h=[pose((*Posts['A'],f)) for f in (False,True)]
    for j in 'BC':
        s=Posts[j]
        records=[]
        for i,Z in enumerate(ends()):
            test=bump([p for p in Hub if p not in port(*s)],turn(Z,s))
            if not test:
                test=f'.keep {positions[j,i,False]} {positions[j,i,True]}'
            records.append(test)
        out+=[f'theorem spurW{j} : SpurList branchW add6 post{j} :=',
              f'  spur_list {g} {h}',
              f'    {arr(records)} (by decide +kernel)','']
    out+=[f'theorem spurW (s : Seat) (e : s=postB ∨ s=postC) : SpurList branchW add6 s := by',
          f'  rcases e with rfl|rfl','  · exact spurWB','  exact spurWC','']
    end_file('SpursW',out)


def save(write):
    for n,s in SAVED.items():
        folder=FOLDER/'twelve' if n.startswith('Ray11x') else FOLDER
        p=folder/(n+'.lean')
        s=s.replace('lean_five.py','lean_wide_caps.py')
        if write:
            p.write_text(s,encoding='utf8',newline='\n')
        if p.read_text(encoding='utf8')!=s:
            raise ValueError(n)
    print('All branches',len(SAVED),'modules')



if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    tails_long(3)
    spurs(3)
    for j in needed():
        caps(3,j)
    print(len(sides(3)),len(longarms()),len(needed()),flush=True)
    save(parser.parse_args().write)
