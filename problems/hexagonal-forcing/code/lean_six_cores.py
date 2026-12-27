"""Complete the short four- and seven-port leaf tests for order six."""
from lean_six_tips import all_bodies,save,header,end_file,SAVED,FOLDER
from lean_leaves import positions,models,local,test
from lean_shapes import seat,claim,points,arr,hall_sets
from lean_five import onstock,combine
from lattice import near,step,canon,valid,adjacency,black,perfect,Poset
import argparse
from collections import Counter
from functools import cache


@cache
def core(z):
    if z==1:
        return [((0,0),)]
    return sorted({canon(set(B)|{x}) for B in core(z-1) for p in B for x in near(p)-set(B)})


def ticket(B,level):
    rows=[]
    for p in B:
        row=[]
        for i in range(6):
            v=step(p,i)
            row.append('.old' if v in B else claim(set(B)|{v},level))
        rows.append(arr(row))
    return '[\n      '+',\n      '.join(rows)+']'


def levels():
    for z in range(2,7):
        L=core(z)
        T=core(z-1)
        name='Loose'+str(z)
        out=header('LooseCore' if z==2 else f'Loose{z-1}')
        out += [f'def bare{z} : Stock := [','  '+',\n  '.join(map(points,L))+']','']
        tests=[]
        for i,B in enumerate(T):
            tag=f'move{z}x{i}'
            tests.append(tag)
            out+=[f'theorem {tag} : AllNext bare{z} {points(B)} :=',
                  f'  moves_all {ticket(B,L)} (by decide +kernel)','']
        out += [f'theorem loose{z} : LooseLevel {z} bare{z} :=',
                f'  loose_next loose{z-1} (by decide) (','    '+onstock(tests)+')','']
        end_file(name,out)


@cache
def hit(u,v):
    a=step(u[0],u[1]+1)
    b=step(*v)
    return b==a or b in near(a)


def picks(P,k):
    if k==0:
        yield []
        return
    for i,t in enumerate(P):
        X=[v for v in P[i+1:] if not (hit(t,v) or hit(v,t))]
        if len(X)<k-1:
            continue
        for Y in picks(X,k-1):
            yield [t]+Y


def describe(B,U):
    k=len(U)
    T=models(B,U)
    G=set(T)
    assert len(T)==len(G) and valid(G)
    adj=adjacency(G)
    if 2*sum(map(black,adj))!=len(adj):
        return B,U,'balance',None
    if not perfect(adj):
        return B,U,'hall',hall_sets(adj)
    P=Poset(G)
    return B,U,'leaf',[local(P,U,j) for j in range(k)]


def cover(k):
    z=2 if k==4 else 6
    Blist=core(z)
    records=[]
    count=Counter()
    pool=[]
    for j,B in enumerate(Blist):
        P=positions(B)
        U=list(picks(P,k))
        i=len(records)
        for V in U:
            c=describe(B,V)
            count[c[2]]+=1
            records.append(c)
        pool.append((i,B,P,U))
    print(k,len(Blist),len(records),count)
    reps=list(map(tuple,all_bodies(k)))
    sets=[]
    group=[]
    limit=12
    weight=0
    for i,b in enumerate(records):
        w=8 if b[2]=='leaf' else 1
        if weight+w>limit:
            sets.append(group)
            group=[]
            weight=0
        group.append((i,b))
        weight+=w
    if group:
        sets.append(group)
    parts={}
    for g,part in enumerate(sets):
        title=f'Verdict{k}G{g}'
        lines=header('Leaves'+str(k))
        for i,c in part:
            parts[i]=title
            lines+=test(k,i,c,reps)
        end_file(title,lines)
    names=[]
    for j,(i,B,P,U) in enumerate(pool):
        name=f'Near{k}x{j}'
        names.append(name)
        out=header('LooseLeaf',f'Leaves{k}',*sorted({parts[y] for y in range(i,i+len(U))}))
        out += [f'def near{k}x{j} : List Seat := '+arr(map(seat,P)),'',
                f'def list{k}x{j} : List (List Seat) := '+arr(arr(map(seat,V)) for V in U),'',
                f'theorem pack{k}x{j} : LooseTest branch{k} {k} {points(B)} := by',
                f'  refine ⟨near{k}x{j},list{k}x{j},by decide +kernel,by decide +kernel,?_⟩',
                '  intro U m']
        if U:
            out+=[f'  simp only [list{k}x{j},List.mem_cons,List.not_mem_nil,or_false] at m',
                  '  rcases m with '+'|'.join(['rfl']*len(U))]
            out+=[f'  · exact leaf{k}_{x}' for x in range(i,i+len(U))]
        else:
            out+=['  contradiction']
        end_file(name,out+[''])
    out=header(f'Loose{z}',*names)
    out+=[f'theorem nearAll{k} : OnStock (LooseTest branch{k} {k}) bare{z} :=',
          '  '+onstock([f'pack{k}x{j}' for j in range(len(Blist))]),'']
    end_file(f'NearAll{k}',out)


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    levels()
    cover(4)
    cover(7)
    save(args,'lean_six_cores.py')


if __name__=='__main__':
    run()
