"""Ordered two-branch shapes containing a 24-cell side within a 46-cell one.
Use a six-port centre with two neutral contacts inside the longer side.
The numbered seats here are ordered even when they have the same colour.
"""
from functools import cache
from nine_frames import spec,stock,usable_ids,turn,bump,Posts,Hub,port,extend_rooms,transform,O,centres
from lean_capes import closed,dominoes,front,start,save,check,points,data
from lean_join import rooms
from lean_offset_rooms import board,ranges,part,row as outer_row
from lean_cape_pages import combine
from lean_capes import arm_mark
from lean_nine_centers import mesh_body,intro,row,seat,pose,arr
from lean_wing_caps import tables,shelling,nodes,opt_order
from lean_long_frames import mask


def emit(n,txt):
    save('lean_crest',n,txt)


@cache
def bodies():
    out=[]
    for j,H in enumerate(centres(6)):
        C,S,P=spec('SE',j)
        assert C==H
        for u,v in P:
            start,post=S[u],S[v]
            for i in usable_ids(C,post,stock('6')):
                Z=stock('6')[i]
                cells=turn(Z,post)
                for f in (False,True):
                    X=set(C+cells)-port(*start)
                    out.append((tuple(sorted(transform(X,*start,O,0,f))),j,u,v,i,f))
    return sorted(out)

@cache
def far():
    return [T for p in ranges(6) for _,_,T in board(6,p)[0]]

@cache
def side(k):
    return far() if k=='L4' else stock(k)
@cache
def placed(tag,j,z,l):
    C,S,p=spec(tag,j)
    I=list(usable_ids(C,S[z],side(l)))
    X=[turn(side(l)[i],S[z]) for i in I]
    return I,X,[(int(mask(x),16),int(mask(closed(x)),16)) for x in X]

@cache
def metadata():
    farset={frozenset(x):i for i,x in enumerate(far())}
    assert len(farset)==len(far())
    lab={frozenset(x):i for i,x in enumerate(stock('6'))}
    out={}
    for T,s in rooms():
        for B,j,u,v,i,f in bodies():
            H,S,P=spec('SE',j)
            a,b=S[u],S[v]
            D=turn(B,s)
            if bump([p for p in D if p!=s[0]],[O]+T):continue
            n=farset[frozenset(D)|set(T[0:]) -front]
            def g(U):
                return set(turn(transform(U,*a,O,0,f),s))
            stem=(set(H)-port(*a))
            C=tuple(sorted(g(stem)|set(T)))
            P=next(iter(g([b[0]])))
            Q=g(port(*b))
            w=next((P,i) for i in range(6) if port(P,i)==Q)
            X=g(turn(stock('6')[i],b))
            x=transform(X,*w,O,0,False)
            r=lab[x]
            assert set(turn(stock("6")[r],w))==X and set(far()[n])|front==set(C)|X
            out[n]=((C,tuple(sorted(T)),w),r)
    assert len(out)==len(far())
    return out

@cache
def frame(F):
    C,T,s=F
    sx,sy=2-min(x for x,y in C),2-min(y for x,y in C)
    def shift(A):return {(x+sx,y+sy) for x,y in A}
    pts=shelling(shift(C))
    cells=[(x-sx,y-sy) for x,y in pts]
    sizes,fields,view=tables(pts)
    P,ids,_,_=view
    x,=[i for i in P.terminals if shift(T)==P.inter[i]]
    y,=[i for i in P.terminals if shift(port(*s))==P.inter[i]]
    i,r=ids.index(x),ids.index(y)
    assert x not in P.sources and (y in P.sources)==bool(s[1]%2)
    f=(1<<sizes[2])-1
    bins,rows=nodes(*view,start=(f,f^(1<<i|1<<r)),choose_order=opt_order)
    assert not any(bins[:2]),(F,bins)
    return sizes,fields,(sx,sy),cells,i,r,rows
@cache
def used():
    return sorted({i for tag in ('FS','SF') for j in range(len(centres(5 if tag=='FS' else 6)))
            for u,v in spec(tag,j)[2] for i in placed(tag,j,v,'L4')[0]})


@cache
def frames():
    return sorted({metadata()[n][0] for n in used()})


def linked(T):
    seq=shelling(set(T))
    def ok(ss):
        return all(p in closed(ss[i+1:]) for i,p in enumerate(ss[:-1]))
    if not ok(seq):seq=seq[::-1]
    assert ok(seq)
    return seq


def shell(n):
    f=frames()[n]
    name=f'CrestStem{n}'
    C,T,s=f
    sizes,fields,shift,cells,i,r,rows=frame(f)
    cuts=[t for t in dominoes(C) if t!=s]
    assert len(cuts)==4
    out=start('CrestGift')
    out+=[mesh_body(name,sizes,fields,shift).replace('digit ','Hex.Table.digit '),
          f'def cells : List Pt := {points(cells)}',
          f'def root : List Pt := {points(linked(T))}',
          f'def post : Seat := {seat(s)}',
          f'def ends : List Seat := {arr(map(seat,cuts))}',
          f'def pins : List (Row {sizes[2]}) := [\n  '+',\n  '.join(row(x) for x in rows)+']','']
    out+=intro('cells')
    out += [f'theorem big : mesh.Socket root.toFinset {i} := by',
            '  apply geometry.outer',
            '  · exact ⟨(1,0),by decide +kernel⟩',
            '  · decide +kernel','  · decide +kernel','  · decide +kernel',
            '  unfold QuotientData.Hits','  decide +kernel','',
            f'theorem small : mesh.Socket (Seat.cap post).toFinset {r} := by',
            '  apply mesh.socket_at (s:=post) geometry.layout',
            '  · decide +kernel','  · decide +kernel','  unfold QuotientData.Hits','  decide +kernel','',
            'theorem mark : Crest.Start cells root post := by',
            '  refine Crest.start (J:=ends) ?_ ?_ ?_ ?_',
            '  · refine geometry.couple (t:=post) big small ?_ ?_ ?_ pins ?_ ?_ ?_',
            '    · unfold simple;decide +kernel','    · unfold simple;decide +kernel',
            '    all_goals decide +kernel',
            '  all_goals decide +kernel','',f'end {name}']
    emit(name,out)


@cache
def index():
    return [(p,i) for p in ranges(6) for i,_ in enumerate(board(6,p)[0])]


def item(n):
    return outer_row(6,*index()[n])


def plus(xs):
    return '('+' ++ '.join(xs)+')'


def group(n):
    return used().index(n)//7


def certified(g):
    name=f'CrestProof{g}'
    mods=set()
    out=[]
    for i in used()[7*g:7*g+7]:
        F,r=metadata()[i]
        a=frames().index(F)
        m,p=arm_mark("6",r)
        ref=f'CrestStem{a}'
        mods.update([m,ref,part(6,index()[i][0])])
        u,v=data(far()[i])
        out += [f'theorem tallK6x{i} : Crest.Tall {item(i)} := by',
                f'  refine Crest.tall {ref}.mark {p} ?_ ?_ ?_ ?_ ?_',
                '  · decide +kernel',
                '  · rw [Saddle.cap,← without_set]',
                '    apply apart_check','    decide +kernel',
                '  · decide +kernel','  · decide +kernel',
                f'  exact from_print (u:={u}) (g:={v}) (by decide +kernel)','']
    emit(name,start(*sorted(mods))+out)


def all_proofs():
    for j in range(group(used()[-1])+1):
        certified(j)

def main():
    for n in range(len(frames())):
        shell(n)
    all_proofs()


if __name__=='__main__':
    check(main)
