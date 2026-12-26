"""Exercise individual proof obligations on real graphs and standalone offsets.
Run with the program compiled from enumerate14.cpp. This is a consistency test,
not a replacement for geometry or for the general lower bound.
"""
from geometry import *
from chain import chain,H,unit
import gzip,sys,subprocess,random
sys.path.insert(0,str(ROOT/'previous'))
from hexagons import cells

def exercise(S,stats,samples):
    try:a=analyse(S)
    except Exception:
        print('FAIL',enc(S),flush=True);raise
    stats['analysed']+=1
    stats['faces']+=len(S)
    if a['one']:
        stats['one_SCC']+=1
        return
    stats['several_SCCs']+=1
    stats['F']+=a['F']
    def store(label,test=True):
        if test:
            stats[label]+=1
            if label not in samples:
                samples[label]=dict(cells=enc(S),result=a)
    for t in a['terminals']:
        stats['terminals']+=1
        store('g=0' if t['g']==0 else 'g=1' if t['g']==1 else 'g>=2')
        store('surplus',t['u']>0)
        store('T_degree_ge3',t['r']>=3)
        store('long',t['long']>1)
        store('long3',t['long']>2)
    for r in a['regions']:
        store(r['case'])
        if 'offset' in r:
            q=r['offset']
            store('repeated',q['repeated']>0)
            store('offset_hole',q['holes']>0)
            store('several_long',q['j']>1)
            store('four_edges',q['s']>2*q['l'])
    for u in a['switches']:
        store('switch_possible',bool(u['candidates']))
        store('several_switches',len(u['used'])>=2)
    return a

def random_disks(rng,N):
    # Add a cell if its previous neighbours occur on a proper interval.
    # Try several densities, uniform, compact and sparsely branched.
    for _ in range(N):
        S={(0,0)}
        target=rng.randint(10,60)
        typ=rng.randrange(3)
        while len(S)<target:
            choices=sorted(adj(S))
            rng.shuffle(choices)
            if typ:
                choices.sort(key=lambda p:len(near(p)&S),reverse=typ==1)
            for p in choices:
                ids={i for i in range(6) if step(p,i) in S}
                if sum((i+1)%6 not in ids for i in ids)!=1:continue
                S.add(p);break
            else:raise ValueError
        if perfect(adjacency(S)):yield S

def oddcores():
    # A standalone expansion can create a hole even when its base has none.
    for l in range(3,10):
        C={(x,y) for x in range(-l,l+1) for y in range(-l,l+1) if max(abs(x),abs(y),abs(x+y))==l}
        for m in range(1,l):
            B=C-{(l,-i) for i in range(m)}
            yield B

def kinds(pm):
    yield 'small',pm
    yield 'fourteen',[dec(x['cells']) for x in json.loads((ROOT/'data'/'nine14.json').read_text())]
    yield 'alternative',[cells(m,e) for m in range(1,24) for e in (0,3)]
    yield 'all_optima',[dec(s) for p in sorted((ROOT/'data'/'optimal').glob('k*.txt.gz'))
        for s in gzip.decompress(p.read_bytes()).decode().splitlines() if s]
    yield 'random',random_disks(random.Random(61226),2000)
    yield 'series',(chain(k,e) for k in [*range(1,33),40,52,75,100] for e in (0,1,3,11))
    from regenerate import stars
    from itertools import islice
    yield 'shared_three',list(islice(stars(),100))
    # Long chains consisting only of four-terminal regions exercise both sides of the switch.
    S=set();trial=[]
    for n in range(13):
        S.update((5*n+(y if n%2 else x),-n+(x if n%2 else y)) for x,y in unit(2))
        trial.append(frozenset(S))
    yield 'all_F',trial

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exe',type=Path,required=True)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    raw=subprocess.run([str(args.exe.resolve()),'--small-perfect'],capture_output=True,check=True)
    pm=[dec(s) for s in raw.stderr.decode().splitlines()]
    assert len(pm)==18360
    log={};examples={}
    for name,seq in kinds(pm):
        stats=Counter()
        for S in seq:exercise(S,stats,examples)
        log[name]=dict(sorted(stats.items()))
        print(name,log[name],flush=True)
    special=[dict(B=enc(B),shell=shell(B,{}, {},set())) for B in oddcores()]
    assert any(q['shell']['holes'] for q in special)
    print('artificial cores',len(special),'with holes after expansion',sum(bool(x['shell']['holes']) for x in special),flush=True)
    report=dict(series=log,examples=examples,cores=special)
    path=ROOT/'data'/'geometry.json.gz'
    data=json.dumps(report,sort_keys=True,separators=(',',':')).encode()
    if args.write:path.write_bytes(gzip.compress(data,mtime=0))
    else:assert gzip.decompress(path.read_bytes())==data

if __name__=='__main__':main()
