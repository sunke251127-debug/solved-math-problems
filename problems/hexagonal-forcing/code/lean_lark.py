"""Order-ten branches with a 33-cell side nested in a 46-cell side.

All four directions and reflections are tracked by explicit transformations.
The emitting layer does not assert feasibility. Proofs for each used
branch join a certified patch and an existing eight-port leaf in Lean.
"""
from functools import cache
from nine_frames import spec,stock,usable_ids,turn,bump,Posts,Hub,port,extend_rooms,transform,O,centres
from lean_capes import closed,dominoes,front,start,save,check,points,data
from lean_join import rooms,records
from lean_nine_centers import mesh_body,intro,row,seat,pose,arr
from lean_wing_caps import tables,shelling,nodes,opt_order
from lean_long_frames import mask


def emit(n,txt):
    save('lean_lark',n,txt)


@cache
def bodies():
    start=Posts['A']
    out=[]
    for j in 'BC':
        post=Posts[j]
        for i,Z in enumerate(stock('P8')):
            cells=turn(Z,post)
            if bump([p for p in Hub if p not in port(*post)],cells):
                continue
            for f in (False,True):
                side=set(Hub+cells)-port(*start)
                out.append((tuple(sorted(transform(side,*start,O,0,f))),j,i,f))
    return sorted(out)


@cache
def far():
    return extend_rooms([t[0] for t in bodies()])[0]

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
    lab={frozenset(x):i for i,x in enumerate(stock("P8"))}
    out={}
    for T,s in rooms():
        for B,j,i,f in bodies():
            D=turn(B,s)
            if bump([p for p in D if p!=s[0]],[O]+T):continue
            n=farset[frozenset(D)|set(T[0:]) -front]
            def g(U):
                return set(turn(transform(U,*Posts['A'],O,0,f),s))
            stem=(set(Hub)-port(*Posts['A']))
            C=tuple(sorted(g(stem)|set(T)))
            P=next(iter(g([Posts[j][0]])))
            Q=g(port(*Posts[j]))
            w=next((P,i) for i in range(6) if port(P,i)==Q)
            X=g(turn(stock('P8')[i],Posts[j]))
            x=transform(X,*w,O,0,False)
            r=lab[x]
            assert set(turn(stock("P8")[r],w))==X and set(far()[n])|front==set(C)|X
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
    assert not bins[0],(F,bins)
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
    name=f'LarkStem{n}'
    C,T,s=f
    sizes,fields,shift,cells,i,r,rows=frame(f)
    cuts=[t for t in dominoes(C) if t!=s]
    assert len(cuts)==2
    out=start('LarkGift')
    out+=[mesh_body(name,sizes,fields,shift).replace('digit ','Hex.Table.digit '),
          f'def cells : List Pt := {points(cells)}',
          f'def root : List Pt := {points(linked(T))}',
          f'def post : Seat := {seat(s)}',
          f'def ends : List Seat := {arr(map(seat,cuts))}',
          'def pins : List (Row 8) := [\n  '+',\n  '.join(row(x) for x in rows)+']','']
    out+=intro('cells')
    out += [f'theorem big : mesh.Socket root.toFinset {i} := by',
            '  apply geometry.outer',
            '  · exact ⟨(1,0),by decide +kernel⟩',
            '  · decide +kernel','  · decide +kernel','  · decide +kernel',
            '  unfold QuotientData.Hits','  decide +kernel','',
            f'theorem small : mesh.Socket (Seat.cap post).toFinset {r} := by',
            '  apply mesh.socket_at (s:=post) geometry.layout',
            '  · decide +kernel','  · decide +kernel','  unfold QuotientData.Hits','  decide +kernel','',
            'theorem mark : Lark.Start cells root post := by',
            '  refine Lark.start (J:=ends) ?_ ?_ ?_ ?_',
            '  · refine geometry.couple (t:=post) big small ?_ ?_ ?_ pins ?_ ?_ ?_',
            '    · unfold simple;decide +kernel','    · unfold simple;decide +kernel',
            '    all_goals decide +kernel',
            '  all_goals decide +kernel','',f'end {name}']
    emit(name,out)


from lean_cape_pages import combine
from lean_capes import arm_mark


@cache
def slices():
    labels={tuple(x):i for i,x in enumerate(far())}
    blocks=[]
    used_all=[]
    for j in range(0,len(bodies()),16):
        take=bodies()[j:j+16]
        Y,R=extend_rooms([a for a,_,_,_ in take])
        I=[labels[tuple(x)] for x in Y]
        used_all+=I
        blocks.append((list(range(j,j+len(take))),I,R))
    assert sorted(used_all)==list(range(len(far())))
    return blocks


def block(n):
    return f'LarkStock{n}'


def plus(terms):
    return '('+' ++ '.join(terms)+')'


def stock_pages():
    def base(*mods):
        return [s for s in start(*mods) if not s.startswith('open Charge')]
    out=base(*(f'LarkSupply{x}' for x in range(len(slices()))))
    br=records('branchG8',[b[0] for b in bodies()])[:-2]
    add=records('addG8',far())[:-2]
    mods=[]
    for i,(B,I,R) in enumerate(slices()):
        carrier=f'LarkSupply{i}'
        emit(carrier,base('LarkBatch')+[br[b] for b in B]+[add[r] for r in I]+[
                f'def splitG8x{i} : Stock := '+arr(f'branchG8row{b}' for b in B),
                f'def groupG8x{i} : Stock := '+arr(f'addG8row{r}' for r in I),''])
        a=base(carrier)
        a += [f'def testG8x{i} : List (List Mark) := [','  '+',\n  '.join(R)+']','',
              f'theorem reviewG8x{i} : TailList splitG8x{i} groupG8x{i} :=',
              f'  tails_of_review (K:=testG8x{i}) (by decide +kernel)']
        emit(block(i),a)
        mods.append(block(i))
    out += ['def branchG8 := '+plus(f'splitG8x{i}' for i in range(len(mods))),
            'def addG8 := '+plus(f'groupG8x{i}' for i in range(len(mods)))]
    emit('TailsG8',out)
    a=base('TailsG8',*mods)
    a += ['theorem addG8_checked : TailList branchG8 addG8 :=',
          '  '+combine([f'reviewG8x{i}' for i in range(len(mods))],'TailList.pair')]
    emit('ReviewG8',a)


def base_spur(*mods):
    return [s for s in start(*mods) if not s.startswith('open Charge')]


def spurs():
    pos={(j,i,f):r for r,(_,j,i,f) in enumerate(bodies())}
    g,h=[pose((*Posts['A'],f)) for f in (False,True)]
    for j in 'BC':
        s=Posts[j]
        names=[]
        for start_i in range(0,len(stock("P8")),32):
            seg=stock("P8")[start_i:start_i+32]
            picks=[]
            for i,Z in enumerate(seg,start_i):
                mark=bump([p for p in Hub if p not in port(*s)],turn(Z,s))
                picks.append(mark or f'.keep {pos[j,i,False]} {pos[j,i,True]}')
            ids=arr(f'addP8row{x}' for x in range(start_i,start_i+len(seg)))
            out=base_spur('TailsG8','TailsP8')
            tag=f'spurG8{j}x{start_i}'
            out += [f'theorem {tag} : SpurList branchG8 {ids} post{j} :=',
                    f'  spur_list {g} {h}',f'    {arr(picks)} (by decide +kernel)']
            names.append((f'LarkSpur{j}x{start_i}',tag))
            emit(names[-1][0],out)
        out=base_spur(*(n for n,_ in names))
        out += [f'theorem spurG8{j} : SpurList branchG8 addP8 post{j} :=',
                '  '+combine([t for _,t in names],'SpurList.pair')]
        emit('LarkSpur'+j,out)
    out=base_spur('LarkSpurB','LarkSpurC')
    out+=['theorem spurG8 (s : Seat) (e : s=postB ∨ s=postC) : SpurList branchG8 addP8 s := by',
          '  rcases e with rfl|rfl','  · exact spurG8B','  exact spurG8C']
    emit('SpursG8',out)


def group(n):
    return used().index(n)//5


def certified(g):
    name=f'LarkProof{g}'
    mods=set()
    out=[]
    for i in used()[5*g:5*g+5]:
        F,r=metadata()[i]
        a=frames().index(F)
        m,p=arm_mark("P8",r)
        ref=f'LarkStem{a}'
        mods.update([m,ref,'LarkSupply'+str(next(j for j,(_,I,_) in enumerate(slices()) if i in I))])
        u,v=data(far()[i])
        out += [f'theorem tallG8x{i} : Lark.Tall addG8row{i} := by',
                f'  refine Lark.tall {ref}.mark {p} ?_ ?_ ?_ ?_ ?_',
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
    stock_pages()
    spurs()
    all_proofs()


if __name__=='__main__':
    check(main)
