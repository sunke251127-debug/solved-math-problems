"""Prove the conditional pin and cardinality bounds on a single wing.
The generated local certificates are checked against the cell sets, independently
of the global assembly tables. Prices three and four reuse existing tail lists.
"""
from lean_assembly import (sets,usable_ids,levels,atlas,tables,near,port,bump,turn,front,
                           Posts,transforms,moved,states,product,canon,arr,seat,points,
                           mesh_body,nodes,row,opt_order,shelling,file_start,end_file,
                           FOLDER,SAVED)
from lean_join import transform, O, extend_rooms, records, pose, Hub
from lean_banks import rows,joint_candidates
from lean_eight import marked
from lean_menus import layout,tag_list
from lean_catalogue8 import places,mask,closed
from lean_cold import analysis,dag
from functools import cache
from collections import Counter

@cache
def picks(k):
    if k<5:
        return {3:[0],4:[0,2]}[k]
    v=joint_candidates(k)
    return [i for i,(a,b,_) in enumerate(rows(k)) if (a,b) in v]


@cache
def all_rows(k):
    return list(rows(k))

@cache
def info(k,j):
    if k<5:
        return marked(k,j)
    cells=all_rows(k)[j][2]
    title=f'fig{k}_{j}'
    _,_,ports,geo,_=layout(cells,title,k)
    P,order,_,_=tables(cells)[2]
    out=[]
    for idx,_ in ports:
        D=P.inter[order[idx]]
        assert len(D)==2
        u,v=D
        p,=near(u)&near(v)&set(cells)
        d=next(d for d in range(6) if port(p,d)==D)
        out.append((p,d))
    return cells,out,geo

@cache
def bodies(k):
    L=set()
    for j in picks(k):
        c,P,_=info(k,j)
        for p,d in P:
            X=set(c)-port(p,d)
            for f in (False,True):
                L.add(tuple(sorted(transform(X,p,d,O,0,f))))
    return sorted(L)

@cache
def wings(k):
    return extend_rooms(bodies(k))[0]

from lean_catalogue8 import header

def hub_caps():
    view=tables(shelling({(x+5,y+5) for x,y in Hub}))[2]
    F,U=nodes(*view,choose_order=opt_order)
    tags,_=analysis(view)
    out=header('PostRows','VaultH')
    out+=['open Charge','namespace VaultH',tag_list(tags),
          'def allRows : List (Row 8) := [\n  '+',\n  '.join(map(row,U))+']','',
          'theorem exactRows : Accurate order tags := by',
          f'  apply certify_list geometry.law (p:={F}) (rows:=allRows)',
          '  · decide +kernel','  · decide +kernel','  · decide +kernel','  · decide +kernel','']
    for s,i in [('postB',1),('postC',0)]:
        out+=[f'theorem mass{i} : PostCap hubCells.toFinset (Seat.cap postA).toFinset',
              f'    (Seat.cap {s}).toFinset (tint postA.2) (tint {s}.2) := by',
              '  rw [show hubCells.toFinset=listed.toFinset from same_iff.mp (by decide +kernel)]',
              f'  apply geometry.post_count exactRows socket6 socket{i} <;> decide +kernel','']
    out+=['end VaultH','']
    end_file('Post13',out)


def row_field(K):
    return '[\n  '+',\n  '.join('⟨'+','.join(map(str,l))+'⟩' for l in K)+']'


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
    F,U=nodes(*view,choose_order=opt_order)
    G,V=nodes(*view,start=(part,part),choose_order=opt_order)
    assert all(not r for r in F[:k]+G[:k])
    assert sum(F)==8*2**k and sum(G)==7*2**k
    queries=[[(i,0)],[(j,0) for j in range(m) if down[i]>>j&1 or i==j]]
    K=dag(view,queries)
    name=f'Cap{k}x{j}'
    text=mesh_body(name,sizes,fields,(sx,sy))
    ref=f'addJ{2*k}row{j}'
    text+=f'def cells : List Pt := {points(S)}\n'
    for label,rs in [('fullTable',U),('fixedTable',V)]:
        text+=f'def {label} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']\n'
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

theorem limb : Limb basePair.toFinset {ref}.toFinset true {k} := by
  apply mesh.limb_check (S:=basePair) (X:={ref}) {i} false order nextStep fullTable fixedTable cells
    (by decide) data_ok.layout shell data_ok.good data_ok.law data_ok.paths
  · unfold simple
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem volume : ArmCap basePair.toFinset {ref}.toFinset true {k} := by
  apply mesh.arm_checked (S:=basePair) (X:={ref}) {i} order nextStep countTable cells (1,0)
    data_ok.layout data_ok.good data_ok.law data_ok.paths
  all_goals decide +kernel

end {name}
"""
    return text

def caps(k,ids):
    out=header('ArmRows',f'TailsJ{2*k}')
    out+=['set_option maxHeartbeats 44000000','set_option maxRecDepth 26000','']
    for j in ids:
        out.append(arm(k,j,wings(k)[j]))
    end_file(f'Caps{k}g{ids[0]}',out)


def tails_long(k):
    label=f'J{2*k}'
    Y,C=extend_rooms(bodies(k))
    assert Y==wings(k)
    out=header('TailCheck')
    out+=records(f'branch{label}',bodies(k))
    out+=records(f'add{label}',Y)
    end_file('Tails'+label,out)
    out=header('Tails'+label)
    out+=['set_option maxHeartbeats 100000000','set_option maxRecDepth 26000']
    out+=[f'def add{label}codes : List (List Mark) := [','  '+',\n  '.join(C)+']','',
          f'theorem add{label}_checked : TailList branch{label} add{label} :=',
          f'  tails_of_review (K:=add{label}codes) (by decide +kernel)','']
    end_file('Review'+label,out)


def sides(k,j):
    c,P,geo=info(k,j)
    title=f'fig{k}_{j}'
    module=f'Checks{k}x{j}'
    name=f'Placed{k}x{j}'
    label=f'J{2*k}'
    reps=bodies(k)
    lines=header('MarkedClip',module,'Tails'+label)
    lines += ['open Hex.Honey.Charge C'+title,'',
              f'namespace {name}',f'open {module}',
              'def sites : List Seat := '+arr(map(seat,P)), '',
              f'theorem identified : Identified {title} order mesh.block := by',
              '  apply identify mesh nextStep',
              geo.rsplit('  · decide +kernel\n',1)[0].rstrip(),'',
              f'theorem placed : SeatsAt {title} mesh.block posts sites := by',
              '  unfold SeatsAt','  decide +kernel','',f'end {name}','']
    lines += [f'theorem faces{name} : ∀ s ∈ {name}.sites,',
              f'    Posed branch{label} {title}.toFinset s.1 (Seat.cap s).toFinset := by',
              '  intro s hs',f'  simp only [{name}.sites,List.mem_cons,List.not_mem_nil,or_false] at hs',
              '  rcases hs with '+'|'.join(['rfl']*len(P))]
    for p,d in P:
        body=set(c)-port(p,d)
        a,b=[reps.index(tuple(sorted(transform(body,p,d,O,0,f)))) for f in (False,True)]
        g=pose((p,d,False))
        h=pose((p,d,True))
        lines += [f'  · exact fits_two (s:={seat((p,d))}) (i:={a}) (j:={b})',
                  f'      (L:=branch{label}row{a}) (K:=branch{label}row{b}) rfl rfl {g} {h}',
                  '      (by decide +kernel) (by decide +kernel)']
    lines += ['']
    end_file(name,lines)
    return name

@cache
def needed(k):
    return sorted({j for s in {3:'BC',4:'ABC',5:'A',6:'A'}[k] for j in usable_ids(Hub,Posts[s],wings(k))})

@cache
def pieces(k):
    n={3:6,4:3,5:2,6:1}[k]
    u=needed(k)
    return [u[i:i+n] for i in range(0,len(u),n)]

def cap_name(k,j):
    return 'Caps'+str(k)+'g'+str(next(x[0] for x in pieces(k) if j in x))


def locate(k):
    modules=[f'Placed{k}x{j}' for j in picks(k)]
    w='ten' if k==5 else 'dozen'
    label='J'+str(2*k)
    need='' if k==5 else ' (s : SingleSix)'
    extra='' if k==5 else ' s'
    out=header('LeafRules',*modules)
    out+=['open World Charge','',
           f'theorem {w}_leaves{need} : FeeRule {k-3} branch{label} := by',
           '  intro D k i t hk a g p',
           f'  obtain ⟨L,q,z⟩ := D.{w}_cut{extra} hk a g',
           f'  have b : ({k}:ℤ)≤D.target i := by rw [(D.leaf_rates hk a g).2.1];decide',
           f'  rw [show {w}Bank='+arr('fig'+str(k)+'_'+str(j) for j in picks(k))+
              ' by decide +kernel] at q',
           '  simp only [List.mem_cons,List.not_mem_nil,or_false] at q',
           '  rcases q with '+'|'.join(['rfl']*len(modules))]
    for j,name in zip(picks(k),modules):
        out+=['  · obtain ⟨_,F,h⟩ := z',
              f'    have f := D.read_displays {name}.identified Checks{k}x{j}.checked',
              f'      {name}.placed hk a b h.symm',
              f'    exact D.marked_branch (D.optimal_compact hk a i) h.symm faces{name} (f _ p)']
    end_file(f'LongLeaf{k}',out+[''])

def save_all(write):
    for n,s in SAVED.items():
        for f in ['lean_five','lean_join','lean_eight','lean_assembly','lean_catalogue8']:
            s=s.replace(f+'.py','lean_wing_caps.py')
        folder=FOLDER/'twelve' if n.startswith('Caps') else FOLDER
        p=folder/(n+'.lean')
        if write:
            p.write_text(s,encoding='utf8',newline='\n')
        if p.read_text(encoding='utf8')!=s:
            raise ValueError(n)
    print('Wing certificates',len(SAVED),'modules')

def generate():
    hub_caps()
    for k in range(3,7):
        if k>=5:
            tails_long(k)
            for j in picks(k):
                sides(k,j)
            locate(k)
        for g in pieces(k):
            caps(k,g)
        print('price',k,'marked shapes',len(bodies(k)),'tails',len(wings(k)),'certified',len(needed(k)),flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate()
    save_all(parser.parse_args().write)
