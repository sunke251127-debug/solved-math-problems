"""Certify the central tables and the directed marks at order nine."""
import argparse
from itertools import permutations
from nine_frames import spec, FORMS, centres, seats, transforms, tables
from lean_nine_ends import (start, put, short_rows, shuffle, port_list, tag_list,
                            seat, arr, pose)
from lean_wing_caps import nodes, opt_order, mesh_body, row
from lean_catalogue8 import base


def center(tag,j):
    q=FORMS[tag][0]
    if q in (4,6):
        return base(j if q==6 else -1)
    return f'cells{q}x{j}'


def center_name(tag,j):
    if tag=='SB':
        tag='SF'
    return f'NineBase{tag}{j}'


def handle(u,v):
    return f'{u}x{v}'


def obstructions(C,st,k,low):
    P,order,_,_=tables(C)[2]
    n=0 if low==2 else k
    marks,rows=seats(C,n)
    assert [e[0] for e in marks]==st
    ports=[(i,t in P.sources) for s,i,t in marks]
    selected=short_rows(C,n)
    if low:
        for (_,i,t),(_,r,a) in permutations(marks,2):
            for x,y in rows:
                mask=1<<t
                if low==2 or x>>a&1!=(a in P.sources):
                    mask |= 1<<a
                if (y & ~mask).bit_count()<k:
                    selected.add((x,y))
                    break
    return ports,shuffle(selected,order)


def intro(H):
    return [f"""theorem shell : mesh.Correct := by
  unfold Layout.Correct
  decide +kernel

theorem geometry : mesh.CenterTable {H} order nextStep := by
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
"""]


def supports(S,pairs,C,rev):
    from lean_catalogue8 import match
    G=list(transforms(C,set(C)))
    def find(s,t):
        for a,b in pairs:
            for g in G:
                if match(S[a],s,g) and match(S[b],t,g):
                    return a,b,g,False
                if rev=='true' and match(S[b],s,g) and match(S[a],t,g):
                    return a,b,g,True
    if len(S)<2:
        return ['  unfold PairDesk Routes Prices','  decide +kernel']
    split='|'.join(['rfl']*len(S))
    out=['  intro x hx y hy',
         '  simp only [posts,List.mem_cons,List.not_mem_nil,or_false] at hx hy',
         '  rcases hx with '+split+' <;> rcases hy with '+split]
    for s in S:
        for t in S:
            v=find(s,t) if s!=t else None
            if v is None:
                out+=['  · exact .inr (by unfold Prices;decide +kernel)']
            else:
                a,b,g,swap=v
                how='.inr ⟨rfl,' if swap else '.inl ⟨'
                out+=[f'  · exact .inl ⟨({seat(S[a])},{seat(S[b])}),by decide +kernel,',
                      f'      {pose(g)},by decide +kernel,by decide +kernel,',
                      '      '+how+'by decide +kernel,by decide +kernel⟩⟩']
    return out


def pair_table(tag,j,write):
    q,left,right,k,low=FORMS[tag]
    name=center_name(tag,j)
    H=center(tag,j)
    C,S,pairs=spec(tag,j)
    sizes,fields,view=tables(C)
    m=sizes[2]
    ports,tags=obstructions(C,S,k,low)
    rev='true' if left==right else 'false'
    module='MatchScreen' if q==6 else f'Grid{q}'
    out=start('NinthRoute',module,'NinthFloors' if low==1 else 'FourFloors')
    out+=['open Charge','',mesh_body(name,sizes,fields)]
    out+=intro(H)
    var='x' if ports else '_x'
    out+=[tag_list(tags),port_list(m,ports),
          f'def place ({var} : Fin {m}) : Seat := '+
          ''.join(f'if x.val={i} then {seat(s)} else ' for (i,d),s in zip(ports,S))+'((0,0),0)',
          'def choices : List (Seat × Seat) := '+arr('('+seat(S[u])+','+seat(S[v])+')' for u,v in pairs),
          'def moves : List Pose := '+arr(map(pose,transforms(C,set(C)))),'',
          f'theorem pruning : Pruned order (depth {k} {low}) tags posts := by',
          '  refine ⟨geometry.law,?_,?_⟩','  · decide +kernel','  · unfold sweep','    decide +kernel','',
          f'theorem placed : ∀ x ∈ posts, SeatsAt {H} mesh.block [x] [place x.1] := by',
          '  unfold SeatsAt','  decide +kernel','',
          f'theorem checked : PairDesk {H} {rev} {k} {low} tags posts place choices moves := by',
          *supports(S,pairs,C,rev),'',
          'theorem cover {S T Z : Stock} (r : '+rev+'=true → S=T)',
          f'    (z : ∀ p ∈ choices, JoinsAt Z {H} p.1 p.2 S T) :',
          f'    Leads S T Z {k} {low} {H} :=',
          '  chart_route r (geometry.identify (by decide) shell) pruning placed checked z','']
    used={i for p in pairs for i in p}
    for u in sorted(used):
        i=ports[u][0]
        s=S[u]
        out += [f"""theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by
  apply mesh.socket_at (s:={seat(s)}) geometry.layout
  · decide +kernel
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
"""]
    put(name,out+['end '+name,''],write,script='lean_nine_centers')
    for u,v in pairs:
        s,t=S[u],S[v]
        i,r=ports[u][0],ports[v][0]
        assert (s[1]%2,t[1]%2)==(ports[u][1],ports[v][1])
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        idx=handle(u,v)
        out=start(name)
        out+=[f'namespace {name}','']
        tests={2:[('fixed',full,k)],
               1:[('lo',full,k-1),('hi',full^(1<<r),k)],
               0:[('lo',full,k-2),('first',full^(1<<i),k-1),('last',full^(1<<r),k-1),('hi',z,k)]}[low]
        for title,a,d in tests:
            bins,rs=nodes(*view,start=(a,z),choose_order=opt_order)
            assert not any(bins[:d]),(tag,j,u,v,title)
            out += [f'def {title}{idx} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        kind={0:'Credit',1:'HalfCredit',2:'Central'}[low]
        f={0:'four',1:'half',2:'center'}[low]
        extra=f' (Y:=first{idx}) (Z:=last{idx})' if low==0 else ''
        args=f'fixed{idx} ?_ ?_ ?_' if low==2 else (
            f'lo{idx} hi{idx} '+' '.join(['?_']*(4 if low==1 else 6)))
        out += [f'theorem center{idx} : {kind} {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) {k} := by',
                f'  refine geometry.{f} (s:={seat(s)}) (t:={seat(t)}){extra}',
                f'    socket{i} socket{r} ?_ ?_ ?_ {args}',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','']
        put(name+'p'+idx,out+['end '+name,''],write,script='lean_nine_centers')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    for tag in ('FS','SF','SE','ES'):
        for j in range(len(centres(FORMS[tag][0]))):
            pair_table(tag,j,a.write)
        print('Verified centres and pin tables',tag,flush=True)
