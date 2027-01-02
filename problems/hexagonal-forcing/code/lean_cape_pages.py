"""Join positive pages and the certificates excluding every empty centre.

A labelled centre belongs to the cover even if it contributes no drawing.
A separate invariant is evaluated only on pages actually used in the proof
of distinctness.  No assumption about other centres is needed.
"""
from lean_cape_matrix import verify
from lean_cape_trays import dimensions
from lean_capes import start, save, check, basis, model, setting, place_name, arr


def emit(name,out):
    save('lean_cape_pages',name,out)


def light(C):
    def sq(p):
        a,b=p
        return a*a-b*b,b*(2*a+b)
    n=len(C)
    u,v=map(sum,zip(*C))
    a,b=map(sum,zip(*(sq(sq((n*x-u,n*y-v))) for x,y in C)))
    return a*a+a*b+b*b


def ledger(a):
    q,c,l,r,_=model(a)
    return f'Ledger {a} {dimensions(l)[1]+2} {dimensions(r)[1]+2} {c} add{l} add{r}'


def page(a,j):
    H=basis(a,j)
    mo=place_name(a,j)
    name=f'Sail{a}c{j}'
    deps,parts,calls,counts=verify(a,j)
    q,c,l,r,_=model(a)
    d,e=dimensions(l)[1]+2,dimensions(r)[1]+2
    out=start('SailLight',*deps)
    out += [f'namespace {name}','']
    value=None
    if parts:
        value=light(setting(a,j)[0])
        out += ['def casesAt : List Part := '+arr(p+'.book' for p in parts),
                f'def entry := page {H} casesAt','',
                f'theorem all_at : ∀ w ∈ casesAt, Gauge.Checked (OfTree {a}) {d} {e} {H} add{l} add{r} w := by',
                '  intro w h','  simp only [casesAt,List.mem_cons,List.not_mem_nil,or_false] at h',
                '  rcases h with '+'|'.join('rfl' for _ in parts)]
        out+=['  · exact '+p+'.checked' for p in parts]
        out+=['',f'theorem positive : VerifiedPage (OfTree {a}) {d} {e} entry := by',
              f'  apply make_page all_at {mo}.turns',
              '  unfold Saddle.Split','  decide +kernel','',
              f'theorem gleam : Gleam [entry] [{value}] := by',
              '  unfold Gleam','  decide +kernel','']
    out += [f'theorem route : Books.Venue add{l} add{r} '+('entry.stock' if parts else '[]')+f' {c} {H} := by',
            f'  apply {mo}.cover']
    if calls:
        out+=['  intro p h',f'  simp only [{mo}.choices,List.mem_cons,List.not_mem_nil,or_false] at h',
              '  rcases h with '+'|'.join('rfl' for _ in calls)]
        out+=['  · exact '+w for w in calls]
    else:
        out+=['  simp ['+mo+'.choices]']
    out+=['',f'theorem ready : {ledger(a)} [{H}] '+('[entry]' if parts else '[]')+' :=',
          '  '+('Ledger.sole positive route' if parts else 'Ledger.empty route'),'',
          'end '+name]
    emit(name,out)
    return name,value,counts


def combine(keys,op):
    # Lean's ++ infix is left-associative. Keep all the parallel
    # concatenations in the index and proof definitionally identical.
    p=keys[0]
    for key in keys[1:]:
        p=f'{op} ({p}) {key}'
    return p


def prepend(keys,op):
    # A literal list of singleton contributions is best built from the tail.
    p=keys[-1]
    for key in reversed(keys[:-1]):
        p=f'{op} {key} ({p})'
    return p


def bundle(a,j,rows):
    name=f'Coast{a}b{j}'
    cols=[p for p,v,_ in rows]
    lighted=[(p,v) for p,v,_ in rows if v is not None]
    out=start(*cols)
    out += [f'namespace {name}',
            'def tiles : Stock := '+arr(basis(a,i) for i in range(j,j+len(cols))),
            'def leaves : List Page := '+arr(p+'.entry' for p,v in lighted),
            'def keys : List ℤ := '+arr(str(v) for p,v in lighted),'',
            f'theorem checked : {ledger(a)} tiles leaves :=',
            '  '+prepend([p+'.ready' for p in cols],'Ledger.add'),'',
            'theorem values : Gleam leaves keys :=',
            '  '+(prepend([p+'.gleam' for p,v in lighted],'Gleam.union') if lighted else 'Gleam.empty'),'',
            f'end {name}']
    emit(name,out)
    return name


def union(a,boxes,counts):
    name=f'ShoreTree{a}'
    grid='Grow.matchList' if a==3 else f'grid{model(a)[0]}'
    tag={3:'three',4:'four',5:'five'}[a]
    totals='⟨'+','.join(map(str,counts))+'⟩'
    out=start(*boxes)
    out += [f'namespace {name}',
            'def leaves := '+' ++ '.join(p+'.leaves' for p in boxes),
            'def keys := '+' ++ '.join(p+'.keys' for p in boxes),
            'def family := leaves.flatMap Page.stock','',
            f'theorem record : {ledger(a)} {grid} leaves :=',
            '  '+combine([p+'.checked' for p in boxes],'Ledger.add'),'',
            'theorem keys_at : Gleam leaves keys :=',
            '  '+combine([p+'.values' for p in boxes],'Gleam.union'),'',
            f'theorem verified : Result (OfTree {a}) family {totals} := by',
            f'  have s : total (leaves.map Page.score)={totals} := by decide +kernel',
            '  rw [← s]',
            f'  exact record.sum (keys_at.simple (by decide +kernel)) (fun p => Books.covers_{tag} p)','',
            f'theorem frequencies : Frequencies {a} {totals} := verified.count','',
            f'end {name}']
    emit(name,out)


def run(a):
    rows=[page(a,j) for j in range(len(model(a)[4]))]
    weights=[p for _,p,_ in rows if p is not None]
    assert len(set(weights))==len(weights)
    counts=list(map(sum,zip(*(r for _,_,r in rows))))
    print('Tree',a,'centres',len(weights),'counts',counts)
    boxes=[bundle(a,j,rows[j:j+12]) for j in range(0,len(rows),12)]
    union(a,boxes,counts)
    return counts


def main():
    assert run(4)==[35430,403,0,120]


if __name__=='__main__':
    check(main)
