"""A perfect-matchable benzenoid of forcing number k on any h>=9*k-5 cells, k>=2.
The block poset is checked from all graph edges. Optima and forcing numbers
are independently computed from the vertex graph, without using this poset.
"""
from pathlib import Path
import argparse
import csv
import io
from hexagons import graph, solve, require, force_distribution

def construction(k,extra=0):
    require(k>=2 and extra>=0,"parameters")
    R=3*(k-2)
    shape={(x,0) for x in range(R+1)}
    shape.update({(-1,1),(0,-1),(R,1),(R+1,-1)})
    caps={
        'A0':{(-2,1),(-2,2)}|{(-2,r) for r in range(3,3+extra)},
        'A1':{(R+1,1),(R,2)},
        'G0':{(-1,-1),(0,-2)},
        'G1':{(R+2,-1),(R+2,-2)}}
    groups={}
    for i in (0,1):
        x=2*R*i
        groups['Y'+str(i)]={(x+2*i-1,1),(x+2*i-1,-1)}
        if i==0 or R!=0:
            groups['Z'+str(i)]={(x,4),(x,2)}
            groups['X'+str(i)]={(x,-2),(x,-4)}
    if R:
        groups['C']=set(graph({(x,0) for x in range(1,R)}))
    for j in range(1,k-1):
        q=3*j-2
        shape.update({(q,1),(q+1,-1)})
        caps['T'+str(j)]={(q-1,2),(q,2)}
        caps['B'+str(j)]={(q+1,-2),(q+2,-2)}
    for name,cap in caps.items():
        shape.update(cap)
        groups[name]=set(graph(cap))
    return shape,groups,caps


def expected_arcs(k):
    arcs=set()
    for i in ('0','1'):
        u=i if k>2 else '0'
        arcs.update({('G'+i,'X'+u),('X'+u,'Y'+i),('Y'+i,'Z'+u),('Z'+u,'A'+i)})
        if k>2:
            arcs.update({('X'+i,'C'),('C','Z'+i)})
    for j in range(1,k-1):
        arcs.update({('T'+str(j),'C'),('C','B'+str(j))})
    return arcs


def closure(nodes,arcs):
    out=set(arcs)
    for v in sorted(nodes):
        a={x for x,y in out if y==v}
        b={y for x,y in out if x==v}
        out.update((x,y) for x in a for y in b)
    return out


def check(k,e):
    shape,parts,caps=construction(k,e)
    g=graph(shape)
    require(len(shape)==9*k-5+e,"hexagon count")
    require(len(g)==(48 if k==2 else 32*k-14)+4*e,"order")
    owner={x:b for b,vs in parts.items() for x in vs}
    require(set(owner)==set(g) and sum(map(len,parts.values()))==len(g),"partition")
    for key,vs in parts.items():
        if len(vs)==2:
            u,v=sorted(vs)
            require(v in g[u],"pair")
        else:
            # An even boundary cycle goes through every vertex of these blocks.
            L=len(caps[key]) if key!='C' else 3*(k-2)-1
            require(len(vs)==4*L+2,"straight chain")
    arcs={(owner[x],owner[y]) for x in g if x[1]%3==1 for y in g[x] if owner[x]!=owner[y]}
    pred=expected_arcs(k)
    require(pred<=arcs and closure(parts,arcs)==closure(parts,pred),"block order")
    mate,fam=solve(g)
    require(len(mate)==len(g),"perfect")
    require(len(fam)==(12 if k==2 else 2**(k+3)),"number of optima")
    # Compare all optima to the block description, not just their number.
    seen=set()
    for S in fam:
        bits={owner[x]:int(x in S) for x in g if x[1]%3==1}
        require(all((x in S)==(bits[owner[x]]==int(x[1]%3==1)) for x in g),"alternation")
        require(all(bits[x]<=bits[y] for x,y in pred),"order")
        seen.add(tuple(bits[b] for b in sorted(parts)))
    require(len(seen)==len(fam),"bijection")
    hist=force_distribution(g,fam)
    goal={2:8,3:4} if k==2 else {k:2**(k+1)-2,k+1:2**(k+2)-2,k+2:2**(k+1)+2,k+3:2}
    require(hist==goal,"polynomial")
    return (k,e,len(shape),len(g),len(mate)//2,len(fam),min(hist),max(hist),
            " ".join(f"{v}={hist[v]}" for v in sorted(hist)))


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    f=io.StringIO()
    writer=csv.writer(f,lineterminator='\n')
    writer.writerow(["k","extra","cells","vertices","matching","max_sets",
                     "min_force","max_force","force_distribution"])
    for k in range(2,8):
        for e in (0,1,4,11):
            row=check(k,e)
            if not e:print(*row,flush=True)
            writer.writerow(row)
    path=Path(__file__).with_suffix('.csv')
    if args.write:path.write_bytes(f.getvalue().encode())
    else:require(f.getvalue()==path.read_text(encoding='utf8'),'data mismatch')
    print("24 checks PASS")

if __name__=='__main__':
    main()
