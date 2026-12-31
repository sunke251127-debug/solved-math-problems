"""Ordered collision grids for trees with two different sized leaves."""
from lean_pier_trays import dock
from lean_cape_matrix import collision
from lean_cape_pages import combine
from lean_cape_trays import dimensions
from lean_capes import start, save, check, model, basis, stages, place_name, arr


def emit(name,out):
    save('lean_pier_matrix',name,out)


def table(L,R,X,Y):
    count,diag,C=collision(False,X,Y)
    assert diag==0
    out=['def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(C)+']','',
         f'theorem matrix : Charted false ({L}) {R}.panes {count} 0 := by',
         '  apply Charted.checked (C:=collision)','  all_goals decide +kernel','']
    return count,out


def pair(a,j,k,s,t,left,right):
    q,c,l,r,_=model(a)
    H=basis(a,j)
    mo=place_name(a,j)
    n=f'Reef{a}c{j}k{k}'
    A,X,parts=left
    B,Y,_=right
    u,d,i=dimensions(l)
    v,e,h=dimensions(r)
    out=[f'namespace {n}','']
    deps={A,B}
    if len(X)*len(Y)>3700:
        pieces=[]
        total=0
        for p,x,y in parts:
            code=f'{n}r{x}'
            size,body=table(p+'.panes',B,X[x:y],Y)
            emit(code,start('RowStats',p,B)+[f'namespace {code}']+body+['end '+code])
            total+=size
            pieces.append(code)
            deps.add(code)
        out += [f'theorem matrix : Charted false {A}.panes {B}.panes {total} 0 :=',
                '  '+combine([p+'.matrix' for p in pieces],'Charted.add'),'']
    else:
        total,body=table(A+'.panes',B,X,Y)
        out+=body
    out += [f'theorem fixed : FixedOrder {H} {A}.site {B}.site := by',
            f'  apply FixedOrder.check {mo}.turns','  decide +kernel','',
            f'def book : Part := ⟨({A}.site,{B}.site),layouts false {H} {A}.panes {B}.panes,',
            f'    tally {total} 0 Saddle.identity⟩','',
            f'theorem checked : Listed (OfTree {a}) {d} {e} {H} add{l} add{r} book := by',
            f'  refine labelled_pair (p:={q-2}) (q:={a}) (a:={c}) (f:={u}) (h:={v})',
            f'    (n:={d}) (m:={e}) (i:={i}) (j:={h}) {mo}.center{s}x{t}',
            f'    {A}.good {B}.good {mo}.sockets ?_ ?_ ?_ ?_ ?_ ?_ matrix fixed ?_',
            '  all_goals try decide +kernel','  unfold Books.SmallCode','  decide +kernel','',
            f'end {n}','']
    return n,total,deps,out


def verify(a,j):
    q,c,l,r,_=model(a)
    rows=dock(a,j)
    H=basis(a,j)
    mo=place_name(a,j)
    st=stages(a,j)
    total=0
    names=[mo]
    parts=[]
    calls=[]
    buf=[]
    libs=set()
    weight=0
    for k,(u,v,A,B,ex) in enumerate(st):
        if not A or not B:
            t,letter,hand=(u,l,'L') if not A else (v,r,'R')
            mod=rows[t,letter][0]
            calls.append(f'JoinsAt.vacant{hand} {mod}.denied')
            if mod not in names:
                names.append(mod)
            continue
        n,num,deps,out=pair(a,j,k,u,v,rows[u,l],rows[v,r])
        total+=num
        calls.append(f'listed_cover all_at (List.mem_of_getElem? (i:={len(parts)}) rfl)')
        parts.append(n)
        if buf and weight+len(A)*len(B)>3200:
            key=f'Reef{a}c{j}b{len(names)}'
            names.append(key)
            emit(key,start('PierCost',*sorted(libs))+buf)
            buf=[]
            weight=0
            libs=set()
        buf+=out
        libs.update(deps)
        weight+=len(A)*len(B)
    if buf:
        key=f'Reef{a}c{j}b{len(names)}'
        names.append(key)
        emit(key,start('PierCost',*sorted(libs))+buf)
    return names,parts,calls,total


def main():
    for a in (2,3,5):
        print('Tree',a,sum(verify(a,j)[3] for j in range(len(model(a)[4]))))


if __name__=='__main__':
    check(main)
