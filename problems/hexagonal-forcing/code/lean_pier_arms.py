"""The unequal two-leaf trees 2, 3 and 5.

The price proofs of the fourth and sixth trees are shared, as are the
already certified six-port centre tables and all compatible order-nine
fragments.  Additional ten-port fragments receive independent checks.
"""
from functools import cache
from lean_capes import (header, start, save, check, model, stock, frame, setting, stages, feet, tips,
                        basis, place_name, dominoes, arr, pose, seat, arm_mark, data, front)
from lean_cape_trays import dimensions
from lean_nine_arms import arm_ref, extra, flat_proof


def emit(n,out):
    save('lean_pier_arms',n,out)


@cache
def used(label):
    return sorted({i for a in [2,3,5] for side in range(2) if model(a)[2+side]==label
                   for i in tips(a,side)})


@cache
def new10():
    return sorted(set(used('P10'))-set(extra('P10')))


def source(label,i):
    if label=='P10' and i in new10():
        return f'PierLimb{new10().index(i)//2}',f'Fresh10x{i}.ready'
    return arm_ref(label,i)


def limbs(first=None):
    ids=new10() if first is None else new10()[:first]
    for j in range(0,len(ids),2):
        out=header('LimbCert','TailsP10')+['set_option maxRecDepth 30000','set_option maxHeartbeats 55000000','']
        for u in ids[j:j+2]:
            name,_=source('P10',u)
            t=flat_proof(10,u,stock('P10')[u])
            out.append(t.replace(f'Arm10x{u}',f'Fresh10x{u}').replace('addP8row','addP10row'))
        emit(name,out)


def certificates(label):
    ids=used(label)
    if label=='6':
        assert set(ids)<=set(tips(4,0)+tips(4,1))
        return
    f,n,m=dimensions(label)
    parts={}
    for i in ids:
        name,_=arm_mark(label,i)
        parts.setdefault(name,[]).append(i)
    for name,rows in parts.items():
        out=start('BudMask',*sorted({source(label,i)[0] for i in rows}))
        for i in rows:
            ref=f'add{label}row{i}'
            U=stock(label)[i]
            u,g=data(U)
            slots=dominoes(set(U)|front)
            assert len(slots)==m
            C=arr(map(seat,slots))
            _,test=arm_mark(label,i)
            out += [f'theorem {test} : EndProof {ref} {f} {m} := by',
                    f'  apply certified_end (C:={C}) {source(label,i)[1]}',
                    f'  · exact from_print (u:={u}) (g:={g}) (by decide +kernel)',
                    '  decide +kernel','']
        emit(name,out)


def base(a,j):
    if a==5:
        frame(a,j)
        return
    assert a in (2,3)
    H=basis(a,j)
    q,c,l,r,_=model(a)
    C,S,G,pairs=setting(a,j)
    name=place_name(a,j)
    valid=[(u,v) for u,v,A,B,_ in stages(a,j) if A and B]
    ref='VaultH' if a==2 else f'NineBaseSE{j}'
    lib=[ref] if a==2 else [f'{ref}p{u}x{v}' for u,v in valid]
    out=start('BudVenue','BudMask',*lib)
    out += [f'namespace {name}', 'def motions : List Pose := '+arr(map(pose,G)),
            'def available : List Seat := '+arr(map(seat,dominoes(C))),'',
            f'theorem sockets : Buds {H} {H}.toFinset {q} available := by decide +kernel','',
            f'theorem turns : AllTurns {H} motions := by','  apply all_turns (by decide +kernel)',
            '  unfold Survey','  decide +kernel','']
    if a==3:
        out += [f'def choices := {ref}.choices','',
                'theorem cover {Z : Stock}',
                f'    (z : ∀ p ∈ choices, JoinsAt Z {H} p.1 p.2 add{l} add{r}) :',
                f'    Books.Venue add{l} add{r} Z {c} {H} :=',
                f'  Books.venue_works (by simp) ({ref}.geometry.identify (by decide) {ref}.shell)',
                f'    {ref}.pruning {ref}.placed {ref}.checked z','']
    for u,v in valid:
        s,t=S[u],S[v]
        old=str(19+v) if a==2 else f'{u}x{v}'
        out += [f'theorem center{u}x{v} : Central {H}.toFinset (Saddle.cap {seat(s)}) (Saddle.cap {seat(t)})',
                f'    (tint ({seat(s)} : Seat).2) (tint ({seat(t)} : Seat).2) {c} :=',
                f'  {ref}.center{old}','']
    emit(name,out+['end '+name])


def main():
    limbs()
    for label in ('6','P8','P10'):
        certificates(label)
    for a in (2,3,5):
        for j in range(len(model(a)[4])):
            base(a,j)


if __name__=='__main__':
    check(main)
