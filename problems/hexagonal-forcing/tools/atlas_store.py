"""Compact random-access representation of all k=9..12 optimal coordinates.
Each record has h-1 bytes. Sorted cells start with (0,0); enc = 128*dq+dr.
Rows are independently indexed. The compression window never exceeds STEP rows.
No third-party library is required. NumPy only accelerates the data conversion.
"""
from pathlib import Path
from base64 import b64encode,b64decode
from hashlib import sha256
import zlib,gzip,json,sys
BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/'code'))
from catalogue import key
from chain import H,chain
STEP=4096
TREE=BASE/'data'/'trees'
STAMP=BASE/'tmp'/'atlas-large.json'
try:
    import numpy as np
except ImportError:
    np=None

def code_cells(raw,h):
    assert len(raw)%(2*h)==0
    if np is not None:
        g=np.frombuffer(raw,dtype='u1').reshape(-1,h,2).astype('i2')
        assert (g[:,0,:]==[0,128]).all()
        dx,dy=np.diff(g,axis=1).transpose(2,0,1)
        assert (dx>=0).all() and (dx<=1).all() and (dy<64).all() and (dy>=-64).all()
        d=128*dx+dy
        assert (d>0).all() and (d<192).all()
        return d.astype('u1').tobytes()
    out=bytearray()
    for i in range(0,len(raw),2*h):
        assert raw[i:i+2]==b'\x00\x80'
        for j in range(i+2,i+2*h,2):
            x=raw[j]-raw[j-2];y=raw[j+1]-raw[j-1]
            assert x in (0,1) and -64<=y<64 and 128*x+y>0
            out.append(128*x+y)
    return bytes(out)

def derive(reuse=None):
    chunks=[]
    records=[]
    for k in range(9,13):
        h=H(k)
        rec=json.loads((TREE/f'check{k}.json').read_text(encoding='utf8'))
        target=key(chain(k))
        c=0;sub=[];where=None;star=None;neg=None
        for fn,x in rec['files'].items():
            if not x['total']:continue
            with gzip.open(TREE/fn,'rb') as f:
                m=0;start=len(chunks);dig=sha256()
                while raw:=f.read(2*h*STEP):
                    dig.update(raw)
                    off=raw.find(target)
                    while off>=0 and off%(2*h):
                        off=raw.find(target,off+1)
                    if off>=0:
                        assert where is None
                        where=c+m+off//(2*h)
                    delta=code_cells(raw,h)
                    if reuse is not None:
                        t=reuse[len(chunks)]
                        assert zlib.decompress(b64decode(t,validate=True))==delta
                    else:
                        t=b64encode(zlib.compress(delta,6)).decode('ascii')
                        assert zlib.decompress(b64decode(t))==delta
                    chunks.append(t)
                    m+=len(raw)//(2*h)
            meta=json.loads((TREE/(fn[:-7]+'.json')).read_text(encoding='utf8'))
            assert m==x['total']==meta['total'] and dig.hexdigest()==meta['sha256']
            for row in x['by']:
                if row['triples'] and star is None:star=c+row['example']-1
                if row['negative'] and neg is None:neg=c+row['example']-1
            sub.append(dict(name=fn,kind=fn.split('_')[1].split('.')[0],base=c,size=m,start=start,
                           min=c+x['extreme'][0]-1,max=c+x['extreme'][1]-1,limits=x['range']))
            c+=m
        assert where is not None and rec['count']==c
        records.append(dict(k=k,h=h,count=c,files=sub,anchor=where,star=star,negative=neg,chunk=STEP))
        print('k',k,c,'chain index',where+1,'compressed groups',len(chunks),flush=True)
    if reuse is not None:assert len(chunks)==len(reuse)
    assert sum(t['count'] for t in records)==3127437-6823
    return records,chunks

def cache():
    STAMP.parent.mkdir(exist_ok=True)
    STAMP.write_text(json.dumps(derive(),separators=(',',':')),encoding='ascii')

if __name__=='__main__':cache()
