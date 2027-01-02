"""Two direct certificates for the order-38 examples. The sequence in
data/split38.json selects the pivots. Neither feasibility nor any row of
the recurrence is trusted from the generator.
"""
import json
from lean_centre12 import OUTPUT,ROOT,check
from lean_junctions import (make, labels, shelling, tables, nodes, row, points,
                            header, END, slices)


def digits(values, readable=False):
    assert all(0 <= n < 1024 for n in values)
    return hex(sum(n << (10*i) for i,n in enumerate(values)))


def source(data):
    A=set(map(tuple,data['cells']))
    assert data['k']==38 and len(A)==len(data['cells'])==329
    T=shelling(A)
    sizes,F,view=tables(T,pack=digits)
    m=sizes[2]
    seq=data['sequence']
    assert sorted(seq)==list(range(m))
    bins,R=nodes(*view,choose_order=lambda *_: seq)
    assert bins==data['bins'] and next(i for i,c in enumerate(bins) if c)==38
    rooms,regions=labels(T,*view[:2])
    marks=sorted(i for i,U in rooms.items() if len(U)==6)
    assert len(marks)==2
    return (38,4,T,sizes,F,bins,R,rooms,regions,marks,view,0,[])


def common(s):
    return (s.replace('lean_junctions.py','lean_split38.py')
            .replace('maxHeartbeats 24000000','maxHeartbeats 98000000')
            .replace('maxRecDepth 15000','maxRecDepth 40000'))


def sample(d):
    obj=source(d)
    name='Shift38'+d['id']
    h,n,m,_,_=obj[3]
    dag=obj[6]

    def block(tag,dep,s):
        assert name+tag not in OUTPUT
        OUTPUT[name+tag]=common(header(dep)+f'\nnamespace {name}\n'+s+f'\nend {name}\n'+END)

    files=dict(make(*obj,family=name))
    # The ten-bit digit can address all 599 matched edges. The auxiliary
    # extension check used for infinite families is not needed here.
    S=files[name]
    S=S[:S.index('def checkRows')]+S[S.index('def terminal0'):]
    OUTPUT[name]=common(S.replace('slot9','slot10').replace('read9','read10')
                        .replace('9*i','10*i').replace('% 512','% 1024'))
    OUTPUT[name+'Fit']=common(files[name+'Fit'])
    S=files[name+'Law']
    S=S[:S.index('private theorem checkRows_0')]+f'end {name}\n'+END
    OUTPUT[name+'Law']=common(S.replace(name+"Fit",name,1))
    batches=[dag[i:i+32] for i in range(0,len(dag),32)]
    def code(batch):
        return '[\n  '+',\n  '.join(map(row,batch))+']'
    sub='\n'.join(f'def batch{i} : List (Row {m}) := '+code(g)
                  for i,g in enumerate(batches))
    val=' ++ '.join('batch'+str(i) for i in range(len(batches)))
    block('Steps',name,sub+f'\n\ndef checkRows : List (Row {m}) := '+val+'\n')
    P=slices('checkRows',len(dag),48)
    rules,final=P.split('private theorem checkRows_complete')
    rules=rules.strip().split('\n\n')
    base=[]
    for i in range(0,len(rules),5):
        tag='Chunk'+str(i//5)
        base.append(name+tag)
        block(tag,name+'Steps\nimport TrineSlices',
              '\n\n'.join(rules[i:i+5]).replace('private theorem','theorem')+'\n')
    part='private theorem checkRows_complete'+final+'''
theorem row_check : order.certify spectrumPoly checkRows=true :=
  order.certify_assembled (by decide +kernel) checkRows_complete

'''
    block('Rows','\nimport '.join(base),part)
    S=files[name+'Test']
    S=S[S.index('theorem junction_report'):S.index('theorem output_label')]
    block('Report',name+'Fit\nimport '+name+'Law\nimport '+name+'Rows',S)


def main():
    for d in json.loads((ROOT/'data/split38.json').read_text('utf8')):
        sample(d)


if __name__=='__main__':
    check(main)
