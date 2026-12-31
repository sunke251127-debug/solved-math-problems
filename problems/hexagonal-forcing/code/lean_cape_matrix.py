"""Two-socket collision tables and an exact isometry test.

The two lists can overlap after turning them.  A nonzero entry supplies a
pair of colliding cells.  Every zero used by the proof is certified by
disjoint integer masks, checked on both lists in the kernel.
"""
from lean_cape_trays import drawer, dimensions, mask
from lean_capes import (start, save, check, basis, model, setting, stages,
                       place_name, arr, pose, closed)
from lean_joint_frames import token


def emit(name,out):
    save('lean_cape_matrix',name,out)


def collision(ex,X,Y):
    good=diag=0
    halos=[int(mask(closed(y)),16) for y in Y]
    rows=[]
    for i,x in enumerate(X):
        m=int(mask(x),16)
        buf=[]
        for r,y in enumerate(Y):
            if m & halos[r]:
                buf.append(token(x,y))
                assert buf[-1]!='(0,0)' or set(x[:1]) & closed(y[:1])
            else:
                buf.append('(0,0)')
                good+=int(not ex or i<=r)
                diag+=int(bool(ex) and i==r)
        rows.append(arr(buf))
    return good,diag,rows


def booth(a,j,k,q,c,l,r,s,t,L,R,ex):
    H=basis(a,j)
    mo=place_name(a,j)
    n=f'Bay{a}c{j}k{k}'
    left,X=L
    right,Y=R
    f=pose(ex) if ex else 'Saddle.identity'
    b='true' if ex else 'false'
    good,diag,rows=collision(ex,X,Y)
    u,d,i=dimensions(l)
    v,e,h=dimensions(r)
    out = [f'namespace {n}','',
           'def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(rows)+']','',
           f'theorem matrix : Charted {b} {left}.panes {right}.panes {good} {diag} := by',
           '  apply Charted.checked (C:=collision)','  all_goals decide +kernel','',
           f'def motion : Pose := {f}','',
           f'theorem rule : MotionRule {H} {left}.site {right}.site {left}.panes {right}.panes {b} motion := by',
           '  constructor',f'  · apply UniqueTurns.of_test {mo}.turns',
           '    unfold Saddle.MatchTest','    decide +kernel']
    if ex:
        out += ['  intro _','  constructor','  · decide +kernel','  · decide +kernel','  · decide +kernel',
                '  · unfold mirrorSide;decide +kernel','  unfold mirrorSide;decide +kernel']
    else:
        out += ['  intro h','  contradiction']
    out += ['',f'def book : Part := ⟨({left}.site,{right}.site),layouts {b} {H} {left}.panes {right}.panes,',
            f'    tally {good} {diag} motion⟩','',
            f'theorem checked : Gauge.Checked (OfTree {a}) {d+2} {e+2} {H} add{l} add{r} book := by',
            f'  refine cost_pair (p:={q-2}) (q:={a}) (a:={c}) (f:={u}) (h:={v})',
            f'    (n:={d}) (m:={e}) (i:={i}) (j:={h}) {mo}.center{s}x{t}',
            f'    {left}.good {right}.good {mo}.sockets ?_ ?_ ?_ ?_ ?_ ?_ matrix rule',
            '  all_goals try decide +kernel','  unfold Books.SmallCode','  decide +kernel','',
            f'end {n}','']
    counts=[good,0,0,0]
    if ex:
        assert ex[2] or ex[1]==3
        counts[1 if not ex[2] else 2+ex[1]%2]=diag
    return n,counts,out


def verify(a,j):
    q,c,l,r,_=model(a)
    drawers,rows=drawer(a,j)
    H=basis(a,j)
    mo=place_name(a,j)
    deps=drawers or [mo]
    st=stages(a,j)
    counts=[0,0,0,0]
    names=[]
    parts=[]
    calls=[]
    buf=[]
    for k,(u,v,A,B,ex) in enumerate(st):
        if not A:
            calls.append(f'JoinsAt.deadL {rows[u,tuple(A),l][0]}.denied')
            continue
        if not B:
            calls.append(f'JoinsAt.deadR {rows[v,tuple(B),r][0]}.denied')
            continue
        L=rows[u,tuple(A),l]
        R=rows[v,tuple(B),r]
        n,num,out=booth(a,j,k,q,c,l,r,u,v,L,R,ex)
        counts=list(map(sum,zip(counts,num)))
        calls.append(f'cover_at all_at (List.mem_of_getElem? (i:={len(parts)}) rfl)')
        parts.append(n)
        buf+=out
        if len(parts)%9==0:
            key=f'Bay{a}c{j}b{len(names)}'
            names.append(key)
            emit(key,start('ShoreCount',*deps)+buf)
            buf=[]
    if buf:
        key=f'Bay{a}c{j}b{len(names)}'
        names.append(key)
        emit(key,start('ShoreCount',*deps)+buf)
    return names or deps,parts,calls,counts


def main():
    for a in [4]:
        total=[0]*4
        for j in range(len(model(a)[4])):
            total=list(map(sum,zip(total,verify(a,j)[-1])))
        print('Tree',a,total)


if __name__=='__main__':
    check(main)
