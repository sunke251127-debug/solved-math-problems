"""All centre placements at eleven. Each of the four interface conditions
is verified against the actual central quotient, with constant price three.
"""
import argparse
from itertools import combinations
from lean_catalogue8 import pose, transforms, arr, match
from lean_wing_caps import (tables, port, header, seat, row, nodes, opt_order,
                            end_file, FOLDER, SAVED)
from lean_wide_caps import info
from lean_eight import sides, marked


def options(j):
    C,S=info(j)
    G=list(transforms(C,set(C)))
    pairs=[]
    for u,v in combinations(range(len(S)),2):
        s,t=S[u],S[v]
        if any((match(s,S[r],g) and match(t,S[q],g)) or
               (match(s,S[q],g) and match(t,S[r],g))
               for r,q in pairs for g in G):
            continue
        pairs.append((u,v))
    return pairs


def module(j):
    return f'WideCenter{j}'


def center(j):
    k=3
    c,S=info(j)
    assert (c,S)==marked(3,j)[:2]
    name=module(j)
    H=f'best{k}_{j}'
    word=f'{k}'+chr(65+j)
    sizes,_,view=tables(c)
    m=sizes[2]
    P,order,_,_=view
    out=header('FourFloors','Fixed'+word)
    out += [f'namespace {name}',f'open Charge C{H}',f'abbrev listed := {H}','']
    ports={}
    for a in S:
        idx,=[i for i,h in enumerate(order) if h in P.terminals and port(*a)==P.inter[h]]
        assert (order[idx] in P.sources)==bool(a[1]%2)
        ports[a]=idx
    out += [f"""theorem geometry : mesh.CenterTable listed order nextStep := by
  apply mesh.center_table order nextStep
  · decide
  · unfold Layout.lists
    decide +kernel
  · unfold Layout.Correct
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
    for s,i in ports.items():
        out += [f"""theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by
  apply mesh.socket_at (s:={seat(s)}) geometry.layout
  · decide +kernel
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
"""]
    for u,v in options(j):
        s,t=S[u],S[v]
        i,r=ports[s],ports[t]
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        tag=f'{u}{v}'
        for title,a,d in [('low',full,1),('left',full^(1<<i),2),('right',full^(1<<r),2),('high',z,3)]:
            bins,rs=nodes(*view,start=(a,z),choose_order=opt_order)
            assert not any(bins[:d])
            out += [f'def {title}{tag} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        out += [f'theorem center{tag} : Credit {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) 3 := by',
                f'  refine geometry.four (s:={seat(s)}) (t:={seat(t)}) (Y:=left{tag}) (Z:=right{tag})',
                f'    socket{i} socket{r} ?_ ?_ ?_ low{tag} high{tag} ?_ ?_ ?_ ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','']
    end_file(name,out+['end '+name,''])


def turns():
    out=header("SeatPairs","Fixed3B","Fixed3C","Fixed3D","Fixed3A")
    out += ['set_option maxHeartbeats 50000000','set_option maxRecDepth 30000','']
    for j in range(4):
        word='3'+chr(65+j)
        C,P=info(j)
        pairs=options(j)
        print(j,len(P),pairs)
        out += [f'def wideSeats{j} : List (Seat × Seat) := '+arr('('+seat(P[u])+','+seat(P[v])+')' for u,v in pairs),
                f'def wideMoves{j} : List Pose := '+arr(map(pose,transforms(C,set(C)))),'',
                f'theorem widePairs{j} : SeatPairs best3_{j} Fixed{word}.sites wideSeats{j} wideMoves{j} := by',
                '  unfold SeatPairs','  decide +kernel','']
    end_file('WideTurns',out)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    write=parser.parse_args().write
    for j in (1,2,3):
        sides(3,j)
    for j in (0,1,3):
        center(j)
    turns()
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_wide_centers.py')
        path=FOLDER/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'centres and symmetry tables')
