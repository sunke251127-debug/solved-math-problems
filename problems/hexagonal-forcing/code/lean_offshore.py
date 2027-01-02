"""Three pairs of starting drawings, all with a rightmost usable contact."""
import json
from lean_centre12 import OUTPUT,ROOT,check
from lean_junctions import from_record,make,row


def records():
    return json.loads((ROOT/'data/offshore.json').read_text('utf8'))


def main():
    for rec in records():
        name=f'Offshore{rec["k"]}{rec["id"]}'
        sample=from_record(rec)
        for f,s in make(*sample,family=name):
            assert f not in OUTPUT
            if f==name:
                # Keep elaboration depth bounded even for 700-row certificates.
                for field,dag in [('checkRows',sample[6]),('cutRows',sample[-1])]:
                    n=sample[3][2]
                    groups=[dag[i:i+48] for i in range(0,len(dag),48)]
                    def code(batch):
                        return '[\n  '+',\n  '.join(map(row,batch))+']'
                    head=f'def {field} : List (Row {n}) := '
                    orig=head+code(dag)
                    assert orig in s
                    sub='\n'.join(f'def {field}Part{i} : List (Row {n}) := '+code(g)
                                  for i,g in enumerate(groups))
                    val=' ++ '.join(field+'Part'+str(i) for i in range(len(groups)))
                    s=s.replace(orig,sub+'\n'+head+val)
            OUTPUT[f]=(s.replace('lean_junctions.py','lean_offshore.py')
                       .replace('maxHeartbeats 24000000','maxHeartbeats 75000000')
                       .replace('maxRecDepth 15000','maxRecDepth 28000'))


if __name__=='__main__':
    check(main)
