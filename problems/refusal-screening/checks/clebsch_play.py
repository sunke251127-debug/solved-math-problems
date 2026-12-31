"""Replay the 16-core instance. Read the decision table and derive free offers
directly from the available neighbors. No import of the search or lower-bound program.
"""
from itertools import product
from pathlib import Path
import csv,json,sys
from collections import Counter
D=Path(__file__).resolve().parents[1]/'examples'

def read(name):
    with (D/name).open('r',encoding='utf-8-sig',newline='') as h:return list(csv.reader(h))[1:]

data=read('十六核心志愿.csv')
paid={p[0] for p in data if p[-2]=='是'}
first=[p[0] for p in data if p[-1]=='是']
codes={p[0] for p in data[1:]}
cores=['C'+str(i) for i in range(16)]
succ={c:[] for c in cores}
for v in sorted(codes):
    if v.startswith('B'):
        i,j=v[1:].split('-')
        succ['C'+i].append((v,'C'+j))
table=read('第二批名单.csv')

def plan(yes,no):
    """Choose a head. After accepting it, try the prescribed bridges in order."""
    f=13-len(no)
    assert f>=0 and not yes&no
    for u in cores:
        if u in no:continue
        ready=[(v,j) for v,j in succ[u] if v in yes and j in yes]
        if ready:return u,ready[:1]
    for u in cores:
        if u in no:continue
        available=[(v,j) for v,j in succ[u] if v not in no and j not in no]
        prepared=[(v,j) for v,j in available if j in yes]
        if len(available)>f and len(prepared)>=f:
            selected=prepared[:f]
            return u,selected+[next(edge for edge in available if edge not in selected)]
    raise AssertionError((sorted(yes),sorted(no)))

def check_continuation(yes,no,stats):
    # At each unresolved offer check both answers. The positive branch ends
    # once the destination is forced. Only refusal can require further search.
    while True:
        u,options=plan(yes,no)
        assert u not in no
        stats['heads']+=1
        f=13-len(no)
        seen=set()
        for v,w in options:
            assert v not in seen and (v,w) in succ[u] and v not in no and w not in no
            assert w in yes or f==0
            stats['positive completions']+=1
            seen.add(v)
            if v in yes or f==0:break
            f-=1
        else:raise AssertionError('No completion after the last refusal')
        if u in yes or len(no)==13:return
        no=no|{u}

def verify():
    assert len(first)==10 and len(table)==1024 and len(paid)==53
    stats=Counter()
    for index,(elt,bits,failed,batch,size) in enumerate(table):
        assert int(elt)==index and bits=='s'+format(index,'010b')
        no={u for u,t in zip(first,bits[1:]) if t=='0'}
        assert no==set(failed.split())
        yes=set(first)-no
        Q=batch.split()
        assert len(Q)==int(size)==len(set(Q))<=5 and set(Q)<=codes-set(first)
        for answers in product((False,True),repeat=len(Q)):
            bad={x for x,b in zip(Q,answers) if not b}
            if len(no|bad)>13:
                stats['over cap']+=1
                continue
            stats['paid transcripts']+=1
            check_continuation(yes|(set(Q)-bad),no|bad,stats)
    print('All 1024 rows verified.',dict(stats))
    assert max(int(t[4]) for t in table)==5

def replay(F,two):
    assert len(F)<=13 and F<=codes
    if two:
        i=int(''.join('0' if x in F else '1' for x in first),2)
        extra=table[i][3].split()
        print('首批',*first)
        print('第二批查表第',i,'号',*extra)
        Q=set(first+extra)
    else:Q=paid
    no=F&Q;yes=Q-no
    print('付费询问',len(Q),'人。已知拒绝者',*sorted(no) or ['无'])
    while True:
        u,path=plan(yes,no)
        if u in F:
            print('正式邀请被拒',u)
            no.add(u)
            continue
        print('第一位接受者',u)
        for v,w in path:
            if v in F:
                print('中间人拒绝',v)
                continue
            assert w not in F
            print('成功路径',u,'→',v,'→',w,'　名次改善合计 4，已达保底 3。')
            return
        raise RuntimeError('Failed to complete an accepted path')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Disable -O')
    if sys.argv[1:]==['--verify']:verify()
    else:
        F=set(sys.argv[1:])
        if len(F)>13 or not F<=codes:raise SystemExit('至多输入 13 个可调剂的学生编号，见志愿表。')
        print('【固定名单】')
        replay(F,False)
        print('【两批】')
        replay(F,True)
