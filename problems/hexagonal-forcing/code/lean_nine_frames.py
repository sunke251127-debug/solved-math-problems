"""Rebuild binary frames and measure all eight classes of placement tables.

The placement code uses only the small shelves and allowed end attachments.
The rows in data/trees enter later, only to verify the exact coordinate match.
"""
import argparse
import gzip
from functools import cache
from collections import Counter
from catalogue import key
from nine_frames import FORMS, options, stock, spec, plates, port, turn, bump
from lean_nine_arms import arm_ref
from lean_nine_centers import handle, center, center_name
from lean_nine_ends import start, put, seat, pose, arr, FOLDER
from lean_wing_caps import closed, points
from lean_long_frames import mask, combine
from lean_wide_frames import bins32, glue
from shape_moments import signature
import lean_pivot_frames as pivots

TAGS={'HD':'F-6-10','HE':'F-8-8','SE':'6-6-8','ES':'6-6-8',
      'FS':'F-5-6-6','SF':'F-5-6-6','SB':'F-F-2-6-6','TR':'F-F-2-6-6'}
COUNTS={'HD':5936,'HE':2309,'SE':6796,'ES':5245,
        'FS':9819,'SF':13497,'SB':32854,'TR':5561}
FEE={'P10':5,'P8':4,'6':3,'W':4,'5':2,'V':2}
BOARDS={}
DATA=FOLDER.parent/'data'


def write_frame(name,out,write):
    put(name,out,write,core=False,script='lean_nine_frames')


def code(tag,j,u,v):
    return f'{tag}{j}p{u}x{v}'


def label(tag,j,u,v):
    return 'Map9'+code(tag,j,u,v)


def tail_module(x):
    return 'Tails'+x


def base_module(tag,j):
    return 'VaultH' if tag[0]=='H' else center_name(tag,j)


def plan(C,s,x,ids):
    rem=[p for p in C if p not in port(*s)]
    ranks={r:i for i,r in enumerate(ids)}
    marks=[]
    for i,a in enumerate(stock(x)):
        d=bump(rem,turn(a,s))
        assert (not d)==(i in ranks)
        marks.append(d or f'.save {ranks[i]}')
    return arr(marks)


def pane_piece(module,H,s,x,ids,X,offset,out):
    k=FEE[x]
    deep=x in ('W','5','V')
    kind,cls=('DeepBoard','DeepPins') if deep else ('Board','BoardLimbs')
    out += [f'namespace {module}',f'def site : Seat := {seat(s)}','def panes : List Panel := [']
    out += ['  '+',\n  '.join('⟨'+points(z)+f',{offset+i},{mask(z)},{mask(closed(z))}⟩'
                             for i,z in enumerate(X))+']','']
    p=f'{cls}.nil site {k}'
    for i,d in reversed(list(enumerate(ids))):
        z=X[i]
        p=(f'{cls}.add (s:=site) (X:=add{x}row{d}) (j:={i+offset}) '
           f'(u:={mask(z)}) (v:={mask(closed(z))})\n    {arm_ref(x,d)[1]} (\n    {p})')
    out += [f'theorem limb : {cls} site {k} panes :=','  '+p,'',
            f'theorem board : {kind} {H} site {k} {len(X[0])} panes := by',
            '  refine ⟨?_,limb⟩','  unfold Panel.facts Panel.ok','  decide +kernel','',
            f'end {module}','']


def tray(tag,j,u,x,ids,X,write):
    C,S,_=spec(tag,j)
    s=S[u]
    H=center(tag,j)
    sig=(H,s,x,tuple(ids))
    if sig in BOARDS:
        return BOARDS[sig]
    name=f'Pane9{tag}{j}u{u}n{len(BOARDS)}'
    BOARDS[sig]=name
    n=12
    kind='DeepBoard' if x in ('W','V','5') else 'Board'
    def opened(I):
        return start('NinthFloors','PlateJoin','PanelFit',base_module(tag,j),
                     *sorted({arm_ref(x,d)[0] for d in I}))
    parts=[]
    for a in range(0,len(ids),n):
        here=ids[a:a+n]
        pkg=name if len(ids)<=n else name+'r'+str(a)
        parts.append(pkg)
        out=opened(here)
        pane_piece(pkg,H,s,x,here,X[a:a+n],a,out)
        if pkg!=name:
            write_frame(pkg,out,write)
    if len(parts)>1:
        out=start(*parts)
        out += [f'namespace {name}',f'def site : Seat := {seat(s)}',
                'def panes := '+' ++ '.join(p+'.panes' for p in parts),'',
                f'theorem board : {kind} {H} site {FEE[x]} {len(X[0])} panes :=',
                '  '+combine(parts,'append','board'),'']
    else:
        out+=[f'namespace {name}']
    out+=[f'def trace : List Mark := {plan(C,s,x,ids)}','',
          f'theorem screen : Accepts {H} site add{x} panes :=',
          '  accepts_of trace (by decide +kernel)','',
          f'end {name}','']
    write_frame(name,out,write)
    return name


def dead(tag,j,u,v,L,R,write):
    name=label(tag,j,u,v)
    _,x,y,*_=FORMS[tag]
    C,S,_=spec(tag,j)
    H=center(tag,j)
    t,b,how=(S[u],x,'no_left') if not L else (S[v],y,'no_right')
    assert not L or not R
    root = 'VaultH' if tag[0]=='H' else center_name(tag,j)+'p'+handle(u,v)
    out=start('NinthRoute',root,tail_module(x),tail_module(y))
    out+=[f'namespace {name}',f'def trace : List Mark := {plan(C,t,b,[])}','',
          f'theorem empty : Accepts {H} {seat(t)} add{b} [] := accepts_of trace (by decide +kernel)','',
          f'theorem cover (Z : Stock) : JoinsAt Z {H} {seat(S[u])} {seat(S[v])} add{x} add{y} :=',
          f'  {how} empty','',f'end {name}','']
    write_frame(name,out,write)


def inspected(C,X,Y,ex,tag,j,u,v,record):
    traces=[]
    matrix=[]
    for i,x in enumerate(X):
        bits=int(mask(x),16)
        ts,ds=[],[]
        for r,y in enumerate(Y):
            d=bump(x,y)
            assert bool(d)==bool(bits & int(mask(closed(y)),16))
            ds.append('('+','.join(d.split()[1:])+')' if d else '(0,0)')
            if d or ex and r<i:
                continue
            A=list(C)+x+y
            assert len(set(A))==len(A)==75
            val,f,h=signature(A)
            assert f+h==int(bool(ex) and i==r)
            assert not f or ex[2]
            assert not h or not ex[2]
            record(tag,j,u,v,i,r,A,val,f,h)
            ts.append((val,int(f),int(h)))
        traces.append(ts)
        matrix.append(arr(ds))
    return traces,matrix


def ranges(traces,w):
    # Keep each independent kernel reduction short.
    lo=0
    size=0
    for i,ts in enumerate(traces):
        if i>lo and (size+len(ts)>150 or (i+1-lo)*w>280):
            yield lo,i
            lo=i
            size=0
        size+=len(ts)
    yield lo,len(traces)


def pieces(tag,j,u,v,H,a,d,ex,traces,matrix,wid,write):
    stem='Rows9'+code(tag,j,u,v)
    sym='true' if ex else 'false'
    g=pose(ex) if ex else '⟨(0,0),0,false⟩'
    names=[]
    for lo,hi in ranges(traces,wid):
        mod=stem+'r'+str(lo)
        names.append(mod)
        rows=sum(traces[lo:hi],[])
        keys=[z[0] for z in rows]
        f,h=[sum(z[i] for z in rows) for i in (1,2)]
        out=start('QuarticBook',a,d)
        out+=['open Quartic','',f'namespace {mod}',
              f'def rank := ({a}.panes.drop {lo}).take {hi-lo}',
              'def keys : List ℤ := '+arr(map(str,keys)), '',
              'def conflict : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(matrix[lo:hi])+']','']
        out+=bins32('bins',keys,'keys',31,25)
        out += [f'theorem data : QPage {sym} {H} rank {d}.panes keys bins {len(keys)} {f} {h} :=',
                f'  ⟨Measured.make {g} (by decide +kernel),',
                '    ⟨conflict,by decide +kernel⟩,bins_ok,by decide +kernel⟩','',
                f'end {mod}','']
        write_frame(mod,out,write)
    return names


def frame(tag,j,u,v,write,record,L=None,R=None):
    name=label(tag,j,u,v)
    if tag=='TR':
        C=pivots.info(j)[0]
        H=pivots.frame_name(j)+'.cells'
        a,X,_=pivots.plate(j,u)
        d,Y,_=pivots.plate(j,v)
        ex=pivots.exchange(j,u,v)
        root=f'Cards9c{j}p01'
    else:
        _,x,y,_,low=FORMS[tag]
        C,X,Y,L,R,ex=plates(tag,j,u,v,L,R)
        H=center(tag,j)
        a=tray(tag,j,u,x,L,X,write)
        d=tray(tag,j,v,y,R,Y,write)
        root='VaultH' if tag[0]=='H' else center_name(tag,j)+'p'+handle(u,v)
    sym='true' if ex else 'false'
    traces,matrix=inspected(C,X,Y,ex,tag,j,u,v,record)
    names=pieces(tag,j,u,v,H,a,d,ex,traces,matrix,len(Y),write)
    rows=sum(traces,[])
    f,h=[sum(z[i] for z in rows) for i in (1,2)]
    count=f'{len(rows)} {f} {h}'
    out=start(root,a,d,*names)
    out+=[f'namespace {name}',f'def family := layouts {sym} {H} {a}.panes {d}.panes','',
          'def keys := '+' ++ '.join(t+'.keys' for t in names),'',
          'def bins := '+glue(names),'',
          f'theorem blocks : QPage {sym} {H} {a}.panes {d}.panes keys bins {count} :=',
          '  '+combine(names,'add','data'),'']
    if tag=='TR':
        out+=[f'theorem valid : SoundStock 9 family := {root}.valid.sound','']
    else:
        cap=(f'VaultH.center{19+v}' if tag[0]=='H' else center_name(tag,j)+'.center'+handle(u,v))
        proof={2:'sound_layout',1:'sound_half',0:'sound_long'}[low]
        out += [f'theorem valid : SoundStock 9 family :=',
                f'  {proof} {sym} {cap} {a}.board {d}.board',
                '    (by decide +kernel) (by decide) (by rw [formula];decide +kernel)','',
                f'private theorem invert : CanSwap {sym} {H} {a}.panes {d}.panes := by']
        if ex:
            out+=['  intro _',f'  refine ⟨{pose(ex)},by decide +kernel,?_,?_⟩',
                  '  · unfold mirrorSide;decide +kernel','  · unfold mirrorSide;decide +kernel']
        else:
            out+=['  intro h;contradiction']
        out+=['',f'theorem cover : JoinsAt family {H} {a}.site {d}.site add{x} add{y} :=',
              f'  blocks.cover {a}.screen {d}.screen invert','']
    out += [f'theorem witness : QBook family 9 keys bins {count} := blocks.book valid','',
            f'end {name}','']
    write_frame(name,out,write)
    return len(rows),f,h,len(names)


def generate(write):
    catalog={}
    for code in sorted(set(TAGS.values())):
        with gzip.open(DATA/'trees'/f'k9_{code}.bin.gz','rb') as stream:
            i=0
            while row:=stream.read(150):
                i+=1
                assert len(row)==150 and row not in catalog
                catalog[row]=(code,i)
    assert len(catalog)==82017
    seen=set()
    records=['family,centre,first_site,second_site,left,right,quartic,mirror,half,archive_row']
    def record(tag,j,u,v,i,r,A,k,f,h):
        group,line=catalog.pop(key(A))
        assert group==TAGS[tag] and k not in seen
        seen.add(k)
        records.append(f'{tag},{j},{u},{v},{i},{r},{k},{int(f)},{int(h)},{line}')
    meta=['family,centre,first_site,second_site,reachable,classes,mirrors,halves,pages']
    tot=Counter()
    for tag in TAGS:
        source=options(tag) if tag!='TR' else [(j,0,1,None,None) for j in range(1,5)]
        for j,u,v,L,R in source:
            if tag!='TR' and (not L or not R):
                dead(tag,j,u,v,L,R,write)
                vals=(0,0,0,0,0)
            else:
                vals=(1,*frame(tag,j,u,v,write,record,L,R))
            n,f,h,b=vals[1:]
            meta.append(f'{tag},{j},{u},{v},'+','.join(map(str,vals)))
            tot[tag]+=n
            tot['mirror']+=f
            tot['half']+=h
            tot['pages']+=b
        print(tag,tot[tag],flush=True)
        assert tot[tag]==COUNTS[tag]
    assert not catalog and len(seen)==82017 and tot['mirror']==154 and tot['half']==156
    for lines,name in [(meta,'nine_frames'),(records,'nine_join')]:
        path=DATA/(name+'.csv')
        text='\n'.join(lines)+'\n'
        if write:
            path.write_text(text,encoding='ascii',newline='\n')
        assert path.read_text(encoding='ascii')==text
    print('Exact archive match',tot)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    a=ap.parse_args()
    generate(a.write)
