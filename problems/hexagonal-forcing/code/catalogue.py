"""Enumerate the sharp systems for k=3..8 from finite incidence signatures.
The physical terminal may have overlapping cap pairs. Every connected four-cell
terminal is considered. Six-cell terminals joining three regions have no
surviving signature in the value DP for k<=8. File encoding uses gzip of whitespace-separated
axial coordinates, with each non-isometric shape listed once.
"""
from splice import *
import hashlib

@lru_cache(None)
def orientations(label,B,odd):
    # Standard geometric frame for a leaf. odd records the global colour of
    # its shared terminal. The map of the two rays is allowed to reverse.
    pool=set()
    for X,j in keys(label,odd)[B]:
        t=X.sign[j]
        for rev in (False,True):
            z=transform(X.S-t.cap(),t.p,t.i,O,0,rev)
            pool.add(z)
    return sorted(pool,key=sorted)

@lru_cache(None)
def standards(label,B,odd):
    # The base cap A of the parent stays in place. Everything else to be
    # added is returned as a set. The template may overlap the two caps.
    A=frozenset(port(O,0))
    visited=set()
    for T,(t,) in bridges(2):
        for S in orientations(label,B,odd):
            leaf=transform(S,O,0,t.p,t.i)
            if not leaf.isdisjoint(T) or leaf&adjacent(T)!={t.p}:continue
            added=frozenset(T-A)|leaf
            if O in added or O in adjacent(added):continue
            visited.add(added)
    return sorted(visited,key=sorted)

@lru_cache(maxsize=64)
def wings(X,s,label,B):
    base=X.S-s.cap()
    near_base=adjacent(base)|base
    out=[]
    for W in standards(label,B,s.i%2):
        ext=transform(W,O,0,s.p,s.i)
        if near_base.isdisjoint(ext):
            out.append((ext,adjacent(ext)|ext))
    return out

def unfold(k,pattern,common,stats):
    for X,sites,B,C in feasible(k,pattern,common):
        stats['abstract']+=1
        # The star case passes through the very same DP as all paths.
        # No case for k<=8 survives the test. Fail loudly on a change.
        assert not common
        left=wings(X,sites[0],pattern[1],B)
        if not C:
            for a,_ in left:
                stats['embedded']+=1
                yield X.S|a
        else:
            right=wings(X,sites[1],pattern[2],C)
            for a,avoid in left:
                for b,_ in right:
                    if avoid.isdisjoint(b):
                        stats['embedded']+=1
                        yield X.S|a|b

# Canonical form using one small nonnegative byte per axis. Pointer equality
# and hashes are not used for classification. This is an exact encoding.
@lru_cache(None)
def images(p):
    a,b=p;out=[]
    for j in range(6):
        out.extend([256*a+b,256*b+a])
        a,b=-b,a+b
    return out

def key(S):
    # An anchored lexicographic pair order requires |dy|<128.
    best=None
    for rot in zip(*(images(p) for p in S)):
        u=min(rot)
        t=sorted(rot)
        if best is None or t[-1]-u<=best[0]:
            row=(t[-1]-u,tuple(x-u+128 for x in t))
            if best is None or row<best:best=row
    import struct
    return struct.pack('>'+str(len(S))+'H',*best[1])

def restore(k):
    return frozenset((x,y-128) for x,y in zip(k[::2],k[1::2]))

def save(k,L,books,write):
    pat='-'.join(str(v) if v else 'F' for v in L)
    loc=ROOT/'data'/'optimal'/f'k{k}_{pat}.txt.gz'
    raw=('\n'.join(enc(restore(v)) for v in sorted(books))+'\n').encode()
    if write:
        loc.parent.mkdir(parents=True,exist_ok=True)
        loc.write_bytes(gzip.compress(raw,mtime=0))
    else:assert raw==gzip.decompress(loc.read_bytes())
    return {'number':len(books),'file':loc.name,'text_sha256':hashlib.sha256(raw).hexdigest()}

def runs(k,write,single):
    docs={}
    for pat in patterns(k):
        book=set()
        counts=Counter();info=[]
        if len(pat)==1:
            if not single:continue
            path=ROOT/'data'/f'regions{pat[0]}.json'
            if path.exists():
                shapes=[dec(x['shape']) for x in json.loads(path.read_text())['list'] if x['k']==k]
            else:
                path=ROOT/'data'/f'rim{pat[0]}.json.gz'
                shapes=[dec(x) for x,d in json.loads(gzip.decompress(path.read_bytes())).items() if min(map(int,d))==k]
            for x in shapes:book.add(key(x))
            assert len(book)==len(shapes)
        for p,common in arrangements(pat):
            counts=Counter()
            before=len(book)
            for S in unfold(k,p,common,counts):
                assert len(S)==H(k)
                book.add(key(S))
            t=dict(pattern=p,star=common,signatures=counts['abstract'],
                   placements=counts['embedded'],new=len(book)-before)
            info.append(t)
            print(k,t,flush=True)
        doc=save(k,pat,book,write)
        doc['cases']=info
        print(doc['file'],len(book),flush=True)
        docs[doc['file']]=doc
        if k>=7 and pat[0]==0:assert key(chain(k)) in book
    if single:
        path=ROOT/'data'/'optimal'/f'k{k}.json'
        txt=json.dumps(docs,indent=2)+'\n'
        if write:path.write_text(txt,encoding='utf8')
        else:assert txt==path.read_text(encoding='utf8')
    print(k,'total',sum(d['number'] for d in docs.values()),flush=True)
    wings.cache_clear();standards.cache_clear();pieces.cache_clear()
    return docs

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--k',type=int,nargs='+',default=[3,4,5,6,7,8])
    p.add_argument('--write',action='store_true')
    p.add_argument('--multi-only',action='store_true')
    args=p.parse_args()
    for k in args.k:runs(k,args.write,not args.multi_only)
