"""Reconstruct the sharp and strict reserve tests on 10- and 12-end clips."""
import argparse
from collections import Counter
from itertools import combinations
from lean_cold import (FOLDER, analysis, tables, shelves, begin, panel,
                       port_list, tag_list)
from lean_shapes import atlas, precompute


def peak(q,j,S):
    name=f'Big{q}x{j}'
    sizes,F,view=tables(S)
    m=sizes[2]
    tags,ports=analysis(view)
    assert len(ports)==q
    n=q//2
    scale=1<<(n-4)
    need=128*scale
    assert min(b.bit_count() for a,b in tags)>=n
    pool=[]
    L=set()
    for x,d in ports:
        marks=[(a,b) for a,b in tags if a>>x&1!=d and b>>x&1 and b.bit_count()==n]
        if marks:
            L.add(marks[0])
        else:
            pool.append((x,d))
    def quiet(P):
        return sum(all(a>>x&1!=d for x,d in P) for a,_ in tags)
    if len(tags)==need:
        mode='sharp'
        assert len(pool)==4
        assert all(quiet([p])==112*scale for p in pool)
        assert all(quiet([u,v])==(100 if u[1]==v[1] else 96)*scale
                   for u,v in combinations(pool,2))
        masks=[()]+[(p,) for p in pool]+list(combinations(pool,2))
        proof="""  · left
    unfold peakTest
    simp [posts]
    decide +kernel"""
    elif quiet(pool)>need:
        mode='cold'
        masks=[tuple(pool)]
        proof='  · exact .inr (.inr (by decide +kernel))'
    else:
        mode='wide'
        assert quiet(pool)>=108*scale
        assert all(quiet([p])>need for p in pool)
        masks=[(),tuple(pool)]+[(p,) for p in pool]
        proof="""  · right;left
    unfold beyondTest
    simp [posts]
    decide +kernel"""
    mesh,rows=panel(name,S,view,sizes,F,masks)
    out=begin(name,S).replace('ForkCold','PeakRule').replace('lean_cold','lean_peak')
    out+=mesh+'\n'+tag_list(sorted(L))+port_list(m,pool)
    out+=f"""
theorem result : PeakRule chart{name} {n} {scale} := by
  apply checked.peaks tags posts
  · decide
  · decide +kernel
  · unfold sweep
    decide +kernel
{proof}

end CChart{name}
end Hex.Honey.Grow
"""
    return 'PeakChart'+name,out,(len(rows),len(L),m,len(tags),j),mode


def peaklist(q):
    return atlas(precompute(10),5)[0][0] if q==10 else shelves(q)


def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--q',type=int)
    ap.add_argument('--index',type=int)
    args=ap.parse_args()
    for q in [args.q] if args.q else [10,12]:
        batch=[]
        freq=Counter()
        for j,S in enumerate(peaklist(q)):
            if args.index is not None and j!=args.index:
                continue
            title,out,info,mode=peak(q,j,S)
            path=FOLDER/(title+'.lean')
            if args.write:
                path.write_text(out,encoding='utf8',newline='\n')
            if path.read_text(encoding='utf8')!=out:
                raise ValueError(path.name)
            batch.append(info)
            freq[mode]+=1
        print(q,len(batch),freq,'DAG',sum(r[0] for r in batch),
              'max',max(batch),'max tags',max(r[1] for r in batch),flush=True)

if __name__=='__main__':
    run()
