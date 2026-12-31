"""Finite, solver-independent certificate. Binary labels use order 0000,...,1111.
Generate a 13-refusal ranked instance and validate the 53-person list. No network or solver.
"""
from itertools import combinations
from pathlib import Path
from math import comb
import csv, json, sys
from ordered_check import test
from hamming import conflicts, support

m=16
R=range(m)
E=[(i,j) for i,j in combinations(R,2) if (i^j).bit_count()<=2]
paid=[10,11,12,13,14,17,18,31,33,38,40,43,44,45,46,50,51,52,53,54,
      55,56,57,58,59,60,61,62,63,64,65,66,67,71,72,73,74,77,78,79]
cores=set(R)-{0,1,6}
full=[E[i] for i in paid]
Q=sorted(cores|{m+i for i in paid})
G=set(E)
def label(i):
    if i<m:return 'C'+str(i)
    a,b=E[i-m]
    return f'B{a}-{b}'

def verify():
    assert len(E)==80 and all(any(e in G for e in combinations(S,2)) for S in combinations(R,3))
    assert all(sum(i in e for e in E)==10 for i in R)
    assert len(Q)==53 and len(cores)==13
    assert len(set(paid))==40 and all(b in cores for a,b in full)
    pairs=list(conflicts(E))
    assert len(pairs)==40 and sorted(x for e in pairs for x in e)==list(range(80))
    assert all((i in paid)+(j in paid)==1 for i,j in pairs)
    assert test(m,E,1,Q,16) is None
    # Count the unchecked edges that must be tried after the first acceptance.
    # Check all survivors, including sets larger than five and the degenerate triples.
    n=0
    for h in range(3,17):
        for S in combinations(R,h):
            n+=1
            if any(a in S and b in S for a,b in full):continue
            possible=False
            for a in S[:2]:
                targets=[b for b in S if (a,b) in G]
                if len(targets)>h-3 and len(cores.intersection(targets))>=h-3:
                    possible=True
            assert possible,S
    assert n==65399
    return pairs

def write(out,pairs):
    payload={'r':13,'T':3,'initial':list(map(label,range(96))),
       'explanation':'Ck = core with numeric label k, Bi-j = private student on i to j. The anchor never moves.',
       'edges':E,'paired_conflict_indices':pairs,'batch1_optimal':list(map(label,Q)),
       'two_batch_first':list(map(label,[3,4,5,7,8,9,10,11,13,14]))}
    (out/'十六核心证书.json').write_text(json.dumps(payload,indent=2),encoding='utf8')
    with (out/'十六核心志愿.csv').open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f)
        w.writerow(['学生','原课题','原导师组','原组容量','第1志愿','第2志愿','第3志愿','最优单批询问','两批中的首批询问'])
        w.writerow(['anchor','fixed','EXPAND',1,'fixed','','','',''])
        for t in range(96):
            name=label(t);old='P'+name
            if t<16:
                incoming=sum(j==t for i,j in E)
                group='S'+str(t);q=1
                pref=(['X'+str(t)] if incoming else [])+['p',old]
            else:
                i,j=E[t-m]
                group='G'+str(j);q=sum(j==u for v,u in E)
                pref=['P'+label(i),old]
            w.writerow([name,old,group,q,*(pref+['']*(3-len(pref))),'是' if t in Q else '',
                '是' if t in [3,4,5,7,8,9,10,11,13,14] else ''])
    with (out/'十六核心课题.csv').open('w',encoding='utf-8-sig',newline='') as f:
        w=csv.writer(f);w.writerow(['课题','导师组','组原容量','组新容量','初始占用'])
        w.writerow(['fixed','EXPAND',1,2,'anchor']);w.writerow(['p','EXPAND',1,2,''])
        for i in R:
            w.writerow(['P'+label(i),'S'+str(i),1,1,label(i)])
            q=sum(b==i for a,b in E)
            if q:w.writerow(['X'+str(i),'G'+str(i),q,q,''])
        for t,(i,j) in enumerate(E,start=m):
            q=sum(b==j for a,b in E);w.writerow(['P'+label(t),'G'+str(j),q,q,label(t)])

def inspect_files(folder):
    def read(k):
        with (folder/k).open(encoding='utf-8-sig',newline='') as fp:return list(csv.reader(fp))[1:]
    people=read('十六核心志愿.csv');projects=read('十六核心课题.csv')
    assert len(people)==97 and len(set(t[0] for t in people))==97
    assert sum(t[7]=='是' for t in people)==53 and sum(t[8]=='是' for t in people)==10
    proj={p[0]:p[1:] for p in projects}
    groups={p[1]:int(p[2]) for p in projects}
    for p in projects:
        assert int(p[2])==groups[p[1]] and int(p[3])==groups[p[1]]+(p[1]=='EXPAND')
        assert sum(t[2]==p[1] for t in people)==int(p[2])
    for v,old,group,quota,*_ in people:assert proj[old]==[group,quota,str(int(quota)+(group=='EXPAND')),v]
    # Reconstruct the effective arcs, starting only from the two CSV files.
    ids={label(i):i for i in range(96)};adj=[{} for _ in range(97)]
    for tag,group in [(96,'EXPAND')]+[(ids[p[0]],p[2]) for p in people[1:]]:
        exposed={p[0] for p in projects if p[1]==group and not p[-1]}
        if tag!=96:exposed.add('P'+label(tag))
        for p in people[1:]:
            pref=[j for j in p[4:7] if j]
            assert pref[-1]==p[1]
            if exposed.intersection(pref[:-1]):
                adj[tag][ids[p[0]]]=max(len(pref)-1-pref.index(j) for j in exposed.intersection(pref))
    assert adj==support(16,E,1)[0]
    payload=json.loads((folder/'十六核心证书.json').read_text(encoding='utf8'))
    assert payload['batch1_optimal']==[p[0] for p in people if p[7]]
    assert payload['two_batch_first']==[p[0] for p in people if p[8]]
    assert list(map(tuple,payload['edges']))==E

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    folder=Path(__file__).resolve().parents[1]/'examples'
    pairs=verify()
    if sys.argv[1:]==['--build']:
        folder.mkdir(exist_ok=True);write(folder,pairs)
    inspect_files(folder)
    print('Order 16, m=16, 80 bridges, 40 paired conflicts; B1=53.')
    print('65,399 core sets, including the 4- and 5-set test.')
    print('Ranked input checked independently. List',','.join(map(label,Q)))
