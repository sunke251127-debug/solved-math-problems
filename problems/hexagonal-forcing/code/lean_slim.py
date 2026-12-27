"""The 125 least-mass multi-region shapes at order six."""
import argparse
import csv
import gzip
from lean_shapes import canon,FOLDER,SAVED,arr
from lean_join import (extend_rooms, place_at, at_post, Core, Strip, start,
                       records, end_file, matrix)
from lean_eight import shape_info
from lean_leaves import models
from lean_banks import witness_shape,STORE,generate


def slim():
    file='k6_F-2-8.txt.gz'
    with gzip.open(STORE/'spectra6.csv.gz','rt',encoding='utf8') as f:
        info=[r for r in csv.DictReader(f) if int(r['maximum_sets'])==2080]
    assert len(info)==125 and all(r['file']==file for r in info)
    assert {r['force_counts'] for r in info}=={'6=166 7=526 8=728 9=504 10=146 11=10'}
    tags={int(r['row']) for r in info}
    with gzip.open(STORE/file,'rt',encoding='ascii') as f:
        return [(file,n,witness_shape([tuple(map(int,v.split(':'))) for v in L.split()]))
                for n,L in enumerate(f,1) if n in tags]


def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    cases=slim()
    gallery={canon(S):(i,list(S)) for i,(_,_,S) in enumerate(cases)}
    assert len(gallery)==125
    files,dags=generate(6,subset=cases,name_tag='Slim')
    print('125 individual witnesses,',dags,'DAG rows')
    W=place_at(extend_rooms(shape_info(4,[0,2]))[0],'A')[0]
    seen=[]
    for p in 'BC':
        Z,M=at_post(2,p)
        assert (len(W),len(Z))==(12,6)
        name=f'side2{p}'
        out=start('HubSelect\nimport Tails2')+records(name,Z)
        out+=[f'def {name}code : List Mark := '+arr(M),'',
              f'theorem {name}_pass : PostTest post{p} add2 {name} :=',
              f'  post_of_review (K:={name}code) (by decide +kernel)','']
        end_file('Post2'+p,out)
        deps=f'Pairs\nimport PostJ8A\nimport Post2{p}\nimport BankSlimData'
        seen+=matrix('Slim','Slim'+p,deps,'hubCells',models(Core,Strip),
                     'sideJ8A',W,name,Z,gallery=gallery)
    assert sorted(seen)==list(range(125))
    for name,s in {**files,**SAVED}.items():
        f=FOLDER/(name+'.lean')
        s=s.replace('lean_join.py','lean_slim.py').replace('lean_banks.py','lean_slim.py')
        if args.write:
            f.write_text(s,encoding='utf8',newline='\n')
        if f.read_text(encoding='utf8')!=s:
            raise ValueError(name)

if __name__=='__main__':
    run()
