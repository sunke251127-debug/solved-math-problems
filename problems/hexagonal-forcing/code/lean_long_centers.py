"""Certify the central tiles and the two states of each socket pair."""
import argparse
from lean_catalogue8 import pose, transforms, arr
from lean_wing_caps import (info, tables, port, header, seat, row, nodes, opt_order,
                            end_file, FOLDER, SAVED)

PAIRS = {(3,0):[(0,2),(0,3)], (4,0):[(0,2),(0,3)], (4,2):[(0,2),(0,3),(1,2)]}


def module(k,j):
    return f'Middle{k}x{j}'


def center(k,j):
    c,S,_=info(k,j)
    name=module(k,j)
    H=f'best{k}_{j}'
    word=f'{k}'+chr(65+j)
    sizes,_,view=tables(c)
    m=sizes[2]
    P,order,_,_=view
    out=header('LongRows','PayCenter','Fixed'+word)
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
    for u,v in PAIRS[k,j]:
        s,t=S[u],S[v]
        i,r=ports[s],ports[t]
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        tag=f'{u}{v}'
        for title,a,d in [('low',full,k-1),('high',z,k)]:
            bins,rs=nodes(*view,start=(a,z),choose_order=opt_order)
            assert not any(bins[:d]) and bins[d]
            out += [f'def {title}{tag} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        for title,goal in [('center','Credit'),('mass','BaseCap')]:
            out += [f'theorem {title}{tag} : {goal} {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                    f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) {k} := by']
            if title=='center':
                out += [f'  refine geometry.credit (s:={seat(s)}) (t:={seat(t)}) socket{i} socket{r}',
                        f'    ?_ ?_ ?_ low{tag} high{tag} ?_ ?_ ?_ ?_',
                        '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                        '  all_goals decide +kernel','']
            else:
                out += [f'  apply geometry.base_count Menu{word}.checked.rows socket{i} socket{r}',
                        '  all_goals decide +kernel','']
    end_file(name,out+['end '+name,''])


def turns():
    out=header("PairTurns")
    for k,j in PAIRS:
        tag=f'{k}x{j}'
        title=f'best{k}_{j}'
        word=f'{k}'+chr(65+j)
        C,P,_=info(k,j)
        pairs=PAIRS[k,j]+([(2,0)] if j==2 else [])
        out += [f'def longSeats{tag} : List (Seat × Seat) := '+arr('('+seat(P[u])+','+seat(P[v])+')' for u,v in pairs),
                f'def longMotions{tag} : List Pose := '+arr(map(pose,transforms(C,set(C)))),'',
                f'theorem pairs{tag} : PairTurns {title} Fixed{word}.sites longSeats{tag} longMotions{tag} := by',
                '  unfold PairTurns','  decide +kernel','']
    end_file('LongTurns',out)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    write=parser.parse_args().write
    for k,j in PAIRS:
        center(k,j)
    turns()
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_long_centers.py')
        path=FOLDER/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(PAIRS),'centers',sum(map(len,PAIRS.values())),'socket pairs')
