"""All 2,121 permitted placements of a long arm on a central seat.
The underlying branch certificates are shared with the order-eleven proof.
"""
from lean_centre12 import (cache, info, options, swap, cap_name, port, turn, bump, longarms,
                           header, points, seat, closed, arr, map_S, save, check)
from lean_long_frames import mask

ROWS=12

@cache
def plate(j,t):
    k=3
    name=f'Rack12c{j}p{t}'
    C,S=info(j)
    H=f'best4_{j}'
    s=S[t]
    ref='addW'
    rem=[p for p in C if p not in port(*s)]
    L=longarms(k)
    hit=[bump(rem,turn(x,s)) for x in L]
    chosen=[i for i,r in enumerate(hit) if not r]
    for u,v in options(j):
        if t==v and swap(j,u,v):
            goal=[map_S(x,swap(j,u,v)) for x in plate(j,u)[1]]
            chosen.sort(key=lambda i:goal.index(set(turn(L[i],s))))
    X=[turn(L[i],s) for i in chosen]
    marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
    n=ROWS
    parts=[]
    for a in range(0,len(chosen),n):
        ids=chosen[a:a+n]
        pkg=name+'x'+str(a)
        parts.append(pkg)
        out=header('LongBoard','Fixed4'+chr(65+j),*sorted({cap_name(k,d) for d in ids}))
        out += [f'namespace {pkg}',f'def site : Seat := {seat(s)}',f'def panes : List Panel := [']
        out += ['  '+',\n  '.join('⟨'+points(x)+f',{a+i},{mask(x)},{mask(closed(x))}⟩'
                          for i,x in enumerate(X[a:a+n]))+']','']
        for cost,fact,letter in [('DeepPins','limb','j')]:
            p=cost+'.nil site '+str(k+1)
            for i,f in reversed(list(enumerate(ids,a))):
                x=X[i]
                p=(f'{cost}.add (s:=site) (X:={ref}row{f}) ({letter}:={i}) '
                   f'(u:={mask(x)}) (v:={mask(closed(x))})\n    ReachWx{f}.{fact} (\n    {p})')
            out += [f'theorem {fact} : {cost} site {k+1} panes :=','  '+p,'']
        out += [f'theorem board : DeepBoard {H} site {k+1} {len(X[0])} panes := by',
                '  refine ⟨?_,limb⟩','  unfold Panel.facts Panel.ok','  decide +kernel','',
                f'end {pkg}','']
        save('lean_racks12',pkg,out)
    def combined(v):
        return ('  '+'('*(len(parts)-1)+parts[0]+'.'+v+
                ''.join('.append '+p+'.'+v+')' for p in parts[1:]))
    out=header('Ranks12',*parts)
    out+=[f'namespace {name}',f'def site : Seat := {seat(s)}',
          'def panes := '+' ++ '.join(p+'.panes' for p in parts),'',
          f'def trace : List Mark := {arr(marks)}','',
          f'theorem screen : Accepts {H} site {ref} panes :=',
          '  accepts_of trace (by decide +kernel)','',
          f'theorem board : DeepBoard {H} site {k+1} {len(X[0])} panes :=',combined('board'),'',
          f'end {name}','']
    out=out[:-2]+[f'theorem shelf : Saddle.Shelf {H} site panes := by',
          '  refine ⟨board,screen,?_,?_⟩',
          '  · decide +kernel','  decide +kernel','',f'end {name}','']
    save('lean_racks12',name,out)
    return name,X,parts



def main():
    for j in range(8):
        print('Centre',j,'seat sizes',[len(plate(j,t)[1]) for t in range(len(info(j)[1]))])


if __name__=='__main__':
    check(main)
