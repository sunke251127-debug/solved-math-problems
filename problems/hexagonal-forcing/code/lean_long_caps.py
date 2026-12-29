"""Generate the two long-branch catalogues and the pin and state proofs.
A branch consists of an end tile, a 13-cell hub and two half-connections.
"""
import argparse
from lean_catalogue8 import Hub
from lean_wing_caps import (Posts, port, turn, bump, O, front, transform,
    wings, extend_rooms, info, usable_ids, cache, header, records, end_file,
    shelling, tables, nodes, opt_order, dag, mesh_body, points, row, row_field,
    SAVED, FOLDER, pose, arr)


@cache
def branches(k):
    start=Posts['A']
    out=[]
    for j in ['B','C']:
        post=Posts[j]
        for i,Z in enumerate(wings(k)):
            cells=turn(Z,post)
            if bump([p for p in Hub if p not in port(*post)],cells):
                continue
            for f in (False,True):
                side=set(Hub+cells)-port(*start)
                out.append((tuple(sorted(transform(side,*start,O,0,f))),j,i,f))
    return sorted(out)

@cache
def longarms(k):
    return extend_rooms([row[0] for row in branches(k)])[0]

def sides(k):
    return [r[0] for r in branches(k)]


@cache
def needed_long(k):
    # With unequal end fees the larger one goes on the first side.
    seats=[(3,0),(4,0),(4,2)] if k==3 else [(3,0)]
    return sorted({i for z,j in seats for C,S,_ in [info(z,j)]
                   for s in (S if k==3 else S[:1]) for i in usable_ids(C,s,longarms(k))})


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
    assert not any(F[:k+1]) and sum(F)==36*2**(k+1)
    queries=[[(i,0)],[(j,0) for j in range(m) if down[i]>>j&1 or i==j]]
    K=dag(view,queries)
    name=f'Reach{k}x{j}'
    text=mesh_body(name,sizes,fields,(sx,sy))
    ref=f'addL{k}row{j}'
    text+=f'def cells : List Pt := {points(S)}\n'
    text+=f'def pinTable : List (Row {m}) := [\n  '+',\n  '.join(map(row,U))+']\n'
    text+=f'def countTable : List (CountRow {m}) := {row_field(K)}\n'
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

theorem volume : LongCap basePair.toFinset {ref}.toFinset true {k+1} := by
  apply mesh.long_checked (S:=basePair) (X:={ref}) {i} order nextStep countTable cells (1,0)
    data_ok.layout data_ok.good data_ok.law data_ok.paths
  all_goals decide +kernel

end {name}
"""
    return text


def cap_name(k,j):
    return f'Reaches{k}x{j}'


def caps(k,j):
    out=header('LongRows',f'TailsL{k}')
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 30000','']
    out.append(arm(k,j,longarms(k)[j]))
    end_file(cap_name(k,j),out)


def tails_long(k):
    label=f'L{k}'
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
    out=header('SpurFit',f'TailsJ{2*k}',f'TailsL{k}')
    out+=['set_option maxHeartbeats 60000000','set_option maxRecDepth 30000','']
    positions={(j,i,f):r for r,(_,j,i,f) in enumerate(branches(k))}
    g,h=[pose((*Posts['A'],f)) for f in (False,True)]
    for j in 'BC':
        s=Posts[j]
        records=[]
        for i,Z in enumerate(wings(k)):
            test=bump([p for p in Hub if p not in port(*s)],turn(Z,s))
            if not test:
                test=f'.keep {positions[j,i,False]} {positions[j,i,True]}'
            records.append(test)
        out+=[f'theorem spur{k}{j} : SpurList branchL{k} addJ{2*k} post{j} :=',
              f'  spur_list {g} {h}',
              f'    {arr(records)} (by decide +kernel)','']
    out+=[f'theorem spur{k} (s : Seat) (e : s=postB ∨ s=postC) : SpurList branchL{k} addJ{2*k} s := by',
          f'  rcases e with rfl|rfl','  · exact spur'+str(k)+'B','  exact spur'+str(k)+'C','']
    end_file(f'Spurs{k}',out)


def save(write):
    for n,s in SAVED.items():
        folder=FOLDER/'twelve' if n.startswith('Reaches') else FOLDER
        p=folder/(n+'.lean')
        s=s.replace('lean_five.py','lean_long_caps.py')
        if write:
            p.write_text(s,encoding='utf8',newline='\n')
        if p.read_text(encoding='utf8')!=s:
            raise ValueError(n)
    print('Long branches',len(SAVED),'modules')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    for k in (3,4):
        tails_long(k)
        spurs(k)
        for j in needed_long(k):
            caps(k,j)
        print('end',k,'bodies',len(sides(k)),'tails',len(longarms(k)),
              'certified',len(needed_long(k)),flush=True)
    save(parser.parse_args().write)
