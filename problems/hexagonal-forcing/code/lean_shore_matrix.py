"""Collision certificates and the exact exchange action for the equal-arm pairs."""
from lean_shore_trays import trays, frame, pairs6, ROWS, mask, closed, start, stem, arr
from lean_shores import pose, check
from lean_shore_long import pairs30
from lean_centre12 import save
from lean_six_frames import all_frames
from lean_joint_frames import token


def emit(name,out):
    save('lean_shore_matrix',name,out)


def survey(a,j):
    H,mod=frame(a,j)
    name=f'ShoreSurvey{a}c{j}'
    out=start(mod,'ShorePages')
    out+=[f'namespace {name}',f'theorem turns : AllTurns {H} {mod}.poses := by',
          '  apply all_turns (by decide +kernel)','  unfold Survey','  decide +kernel',
          f'end {name}']
    emit(name,out)


def bounds(a,k,ex,sz=3):
    left_name,X,parts=trays(a)[k,0]
    d,Y,_=trays(a)[k,1]
    origin=f'ShoreCheck{a}p{k}'
    flag='true' if ex else 'false'
    keys=[]
    good=diag=0
    halos=[int(mask(closed(y)),16) for y in Y]
    for st in range(0,len(parts),sz):
        prefix=origin+'x'+str(st)
        ranks=parts[st:st+sz]
        total=same=0
        proofs=[]
        for i,x in enumerate(X[st*ROWS:(st+sz)*ROWS],st*ROWS):
            m=int(mask(x),16)
            art=[]
            for r,y in enumerate(Y):
                if m & halos[r]:
                    art.append(token(x,y))
                    assert art[-1]!='(0,0)' or set(x[:1]) & closed(y[:1])
                else:
                    art.append('(0,0)')
                    total+=int(not ex or i<=r)
                    same+=int(bool(ex) and i==r)
            proofs.append(arr(art))
        good+=total
        diag+=same
        keys.append(prefix)
        out=start('RowStats',d,*ranks)
        left=' ++ '.join(p+'.panes' for p in ranks)
        out += [f'namespace {prefix}','',
                'def collision : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(proofs)+']','',
                f'theorem matrix : Charted {flag} ({left}) {d}.panes {total} {same} := by',
                '  apply Charted.checked (C:=collision)','  all_goals decide +kernel','',
                'end '+prefix]
        emit(prefix,out)
    out=start(*keys,left_name)
    row=keys[0]+'.matrix'
    for p in keys[1:]:
        row=f'({row}.add {p}.matrix)'
    out+=[f'namespace {origin}',
          f'theorem matrix : Charted {flag} {left_name}.panes {d}.panes {good} {diag} :=',
          '  '+row,'','end '+origin]
    emit(origin,out)
    return origin,good,diag


def motion_blocks(a,k,ex):
    if not ex or a==6:
        return []
    parts=trays(a)[k,0][2]
    rhs=trays(a)[k,1][2]
    assert len(parts)==len(rhs)
    names=[]
    for off in range(0,len(parts),3):
        n=f'ShoreMotion{a}p{k}x{off}'
        names.append(n)
        x=parts[off:off+3]
        y=rhs[off:off+3]
        L=' ++ '.join(p+'.panes' for p in x)
        M=' ++ '.join(p+'.panes' for p in y)
        out=start('ShoreSwap',*x,*y)
        out+=[f'namespace {n}', f'theorem flip : SwapRows {pose(ex)}',
              f'    ({L}) ({M}) := by','  unfold SwapRows mirrorSide',
              '  constructor <;> decide +kernel',f'end {n}']
        emit(n,out)
    return names


def pair(a,k,j,s,t,ex):
    left=trays(a)[k,0][0]
    right=trays(a)[k,1][0]
    f=pose(ex) if ex else 'Saddle.identity'
    b='true' if ex else 'false'
    H,mod=frame(a,j)
    n=f'ShorePair{a}p{k}'
    scan=f'ShoreSurvey{a}c{j}'
    size,good,diag=bounds(a,k,ex,sz=3 if a==6 else 2)
    if a==6:
        entry,=[i for i,r,_,u,v,*_ in all_frames() if r==j and (s,t)==(u,v)]
        center='Central6'+stem(j)
        certificate=f'{center}.pair{entry}'
        ref='addP8'
        d=33
    else:
        assert a==30
        u,v=pairs30()[k][5:7]
        center=mod
        certificate=f'{center}.center{u}x{v}'
        ref='addW'
        d=37
    parts=motion_blocks(a,k,ex)
    out=start(center,scan,size,*parts)
    out += [f'namespace {n}','',
           f'def motion : Pose := {f}','',
           f'theorem rule : MotionRule {H} {left}.site {right}.site {left}.panes {right}.panes {b} motion := by',
           '  constructor',f'  · apply UniqueTurns.of_test {scan}.turns',
           '    unfold Saddle.MatchTest','    decide +kernel']
    if parts:
        proof=parts[0]+'.flip'
        for p in parts[1:]:
            proof=f'({proof}.append {p}.flip)'
        out+=['  intro _',f'  have both : SwapRows motion {left}.panes {right}.panes :=',
              '    '+proof,'  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,both.1,both.2⟩']
    elif ex:
        out += ['  intro _','  constructor','  · decide +kernel','  · decide +kernel','  · decide +kernel',
                '  · unfold mirrorSide;decide +kernel','  unfold mirrorSide;decide +kernel']
    else:
        out += ['  intro h','  contradiction']
    out += ['',f'def book : Part := ⟨({left}.site,{right}.site),layouts {b} {H} {left}.panes {right}.panes,',
            f'    tally {good} {diag} motion⟩','',
            f'theorem checked : Gauge.Checked (OfTree {a}) {d} {d} {H} {ref} {ref} book :=',
            f'  Gauge.pair{a} {certificate} (by decide +kernel)',
            f'    {left}.verified {right}.verified {size}.matrix rule','',
            f'end {n}']
    emit(n,out)
    return good,diag


def matrices(a,rows):
    counts=[0,0,0,0]
    groups={}
    for j in sorted({x[1] for x in rows}):
        survey(a,j)
    for k,j,_,s,t,_,_,_,_,GB,_ in rows:
        ex=GB[0] if GB else None
        n,d=pair(a,k,j,s,t,ex)
        totals=groups.setdefault(j,[0,0,0,0])
        totals[0]+=n
        counts[0]+=n
        if ex:
            mark=1 if not ex[2] else 2+ex[1]%2
            assert ex[2] or ex[1]==3
            counts[mark]+=d
            totals[mark]+=d
    print('Tree',a,'totals',counts,groups)
    return counts


def main():
    assert matrices(6,pairs6())==[13398,261,0,85]
    assert matrices(30,pairs30())[0]==72437


if __name__=='__main__':
    check(main)
