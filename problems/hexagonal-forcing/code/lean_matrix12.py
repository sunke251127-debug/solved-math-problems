"""Order-twelve boards, exact collision matrices and diagonal counts.
No per-shape hash is used by the Lean classification.
"""
from lean_centre12 import (options, swap, credit, base, save, check, header, pose, arr, closed)
from lean_racks12 import plate, ROWS
from lean_joint_frames import token
from lean_long_frames import mask


def emit(name,out):
    save('lean_matrix12',name,out)


def size(j,u,v):
    return f'Check12c{j}p{u}{v}'


def name(j,u,v):
    return f'Pair12c{j}p{u}{v}'


def scan(j):
    return f'Scan12c{j}'


def start(*mods):
    return header(*mods)+['set_option maxHeartbeats 55000000',
                           'set_option maxRecDepth 32000','open Saddle','']


def survey(j):
    n=scan(j)
    out=start('TileTurns','CentreMoves12')
    out+=[f'theorem turns12c{j} : AllTurns best4_{j} centreMoves12c{j} := by',
          '  apply all_turns (by decide +kernel)','  unfold Survey','  decide +kernel']
    emit(n,out)


def bounds(j,u,v,sz=3):
    a,X,parts=plate(j,u)
    d,Y,_=plate(j,v)
    ex=swap(j,u,v)
    origin=size(j,u,v)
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
    out=start(*keys,a)
    row=keys[0]+'.matrix'
    for p in keys[1:]:
        row=f'({row}.add {p}.matrix)'
    out+=[f'namespace {origin}',
          f'theorem matrix : Charted {flag} {a}.panes {d}.panes {good} {diag} :=',
          '  '+row,'','end '+origin]
    emit(origin,out)
    return good,diag


def pair(j,u,v):
    a,X,_=plate(j,u)
    d,Y,_=plate(j,v)
    ex=swap(j,u,v)
    f=pose(ex) if ex else 'Saddle.identity'
    b='true' if ex else 'false'
    c=base(j)
    H=f'best4_{j}'
    n=name(j,u,v)
    good,diag=bounds(j,u,v)
    out=start('Ledger12',credit(j,u,v),scan(j),size(j,u,v))
    out += [f'namespace {n}','',
           f'def motion : Pose := {f}','',
           f'theorem rule : MotionRule {H} {a}.site {d}.site {a}.panes {d}.panes {b} motion := by',
           '  constructor',f'  · apply UniqueTurns.of_test turns12c{j}',
           '    unfold Saddle.MatchTest','    decide +kernel']
    if ex:
        out += ['  intro _','  constructor','  · decide +kernel','  · decide +kernel','  · decide +kernel',
                '  · unfold mirrorSide;decide +kernel','  unfold mirrorSide;decide +kernel']
    else:
        out += ['  intro h','  contradiction']
    out += ['',f'def book : Part := ⟨({a}.site,{d}.site),layouts {b} {H} {a}.panes {d}.panes,',
            f'    tally {good} {diag} motion⟩','',f'theorem closed : Verified {H} book :=',
            f'  certify_board ⟨{c}.minimum,{c}.center{u}{v},{c}.solid{u},{c}.solid{v}⟩',
            f'    {a}.shelf {d}.shelf {size(j,u,v)}.matrix rule','',
            f'end {n}']
    emit(n,out)
    return good,diag


def main():
    res=[0,0]
    for j in range(8):
        survey(j)
        for u,v in options(j):
            n,d=pair(j,u,v)
            res[0]+=n
            res[1]+=d
    print('Classes and symmetric classes',*res)
    assert res==[114144,810]


if __name__=='__main__':
    check(main)
