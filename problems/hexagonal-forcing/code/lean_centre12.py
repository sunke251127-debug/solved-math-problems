"""Certificates for the eight-port centre with two branches at forcing number 12."""
import argparse
from pathlib import Path
from lean_wing_caps import tables,header,nodes,opt_order,seat,row,points,closed,arr
from lean_catalogue8 import pose
from lean_wide_caps import longarms,cap_name
from lean_eight import marked
from lean_wing_caps import port,turn,bump
from lean_catalogue8 import transforms,match,map_S
from itertools import combinations
from collections import Counter
from functools import cache
@cache
def info(j):
 return marked(4,j)[:2]
@cache
def actions(j):
 c,S=info(j)
 out=[]
 for g in transforms(c,set(c)):
    p=[]
    for a in S:
        v,=[t for t,b in enumerate(S) if match(a,b,g)]
        p.append(v)
    out.append((tuple(p),g))
 return out
def options(j):
 C,S=info(j)
 for u,v in combinations(range(len(S)),2):
    if all([u,v]<=sorted([P[u],P[v]]) for P,g in actions(j)):yield u,v
def swap(j,u,v):
 hit=[g for p,g in actions(j) if p[u]==v and p[v]==u]
 assert len(hit)<=1
 return hit[0] if hit else None
@cache
def panes(j,t):
 C,S=info(j)
 s=S[t]
 rem=[x for x in C if x not in port(*s)]
 return [(i,V) for i,U in enumerate(longarms()) if not bump(rem,(V:=turn(U,s)))]


ROOT=Path(__file__).resolve().parents[1]
OUTPUT={}


def save(script,name,lines):
    body='\n'.join(lines+['','end Hex.Honey.Grow',''])
    assert name not in OUTPUT
    OUTPUT[name]=body.replace('lean_five.py',script+'.py')


def check(defs):
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--dev',action='store_true',help=argparse.SUPPRESS)
    args=parser.parse_args()
    defs()
    target=ROOT/'formal' if args.dev else ROOT/'formal'/'twelve'
    for name,body in OUTPUT.items():
        file=target/(name+'.lean')
        if args.write:
            file.write_text(body,encoding='utf8',newline='\n')
        if file.read_text(encoding='utf8')!=body:
            raise ValueError(name)
    print(len(OUTPUT),'Lean modules checked')


def base(j):
    return f'Central12c{j}'


def credit(j,u,v):
    return base(j)+f'p{u}{v}'


def center(j):
    c,S=info(j)
    name=base(j)
    H=f'best4_{j}'
    word='4'+chr(65+j)
    sizes,_,view=tables(c)
    m=sizes[2]
    P,order,_,_=view
    out=header('SeatsReady','Fixed'+word)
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
    for num,s in enumerate(S):
        i=ports[s]
        out += [f"""theorem socket{i} : mesh.Socket (Seat.cap {seat(s)}).toFinset {i} := by
  apply mesh.socket_at (s:={seat(s)}) geometry.layout
  · decide +kernel
  · decide +kernel
  · unfold QuotientData.Hits
    decide +kernel
"""]
        out+=['theorem solid'+str(num)+' : SolidOn '+H+'.toFinset (Seat.cap '+seat(s)+').toFinset :=',
              '  geometry.solid_on socket'+str(i),'']
    out+=['theorem minimum : Optimal '+H+'.toFinset 4 :=',
          '  catalogue4.2.1 _ (by simp [bests4])','']
    save('lean_centre12',name,out+['end '+name])
    for u,v in options(j):
        s,t=S[u],S[v]
        i,r=ports[s],ports[t]
        full=(1<<m)-1
        z=full ^ (1<<i | 1<<r)
        tag=f'{u}{v}'
        out=header(name)+['namespace '+name,f'open Charge C{H}','']
        for title,a,d in [('low',full,2),('left',full^(1<<i),3),('right',full^(1<<r),3),('high',z,4)]:
            bins,rs=nodes(*view,start=(a,z),choose_order=opt_order)
            assert not any(bins[:d])
            out += [f'def {title}{tag} : List (Row {m}) := [\n  '+',\n  '.join(map(row,rs))+']','']
        out += [f'theorem center{tag} : Credit {H}.toFinset (Seat.cap {seat(s)}).toFinset',
                f'    (Seat.cap {seat(t)}).toFinset (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) 4 := by',
                f'  refine geometry.four (s:={seat(s)}) (t:={seat(t)}) (Y:=left{tag}) (Z:=right{tag})',
                f'    socket{i} socket{r} ?_ ?_ ?_ low{tag} high{tag} ?_ ?_ ?_ ?_ ?_ ?_',
                '  · unfold simple;decide +kernel','  · unfold simple;decide +kernel',
                '  all_goals decide +kernel','']
        save('lean_centre12',credit(j,u,v),out+['end '+name])


def turns():
    out=header('SeatPairs',*['Fixed4'+w for w in 'ABCDEFGH'])
    out+=['set_option maxHeartbeats 70000000','set_option maxRecDepth 24000','']
    for j in range(8):
        C,S=info(j)
        word='4'+chr(65+j)
        out+=[f'def centreSeats12c{j} : List (Seat × Seat) := '+
              arr('('+seat(S[u])+','+seat(S[v])+')' for u,v in options(j)),
              f'def centreMoves12c{j} : List Pose := '+arr(pose(g) for _,g in actions(j)),'',
              f'theorem centrePairs12c{j} : SeatPairs best4_{j} Fixed{word}.sites centreSeats12c{j} centreMoves12c{j} := by',
              '  unfold SeatPairs','  decide +kernel','']
    save('lean_centre12','CentreMoves12',out)


def main():
    for j in range(8):
        if info(j)[1]:
            center(j)
    turns()


if __name__=='__main__':
    check(main)
