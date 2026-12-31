"""Reflection test on every ten-cell neutral core and its rim phases.

This script selects the quickest proof per case. The conclusions in
ReflectLane and the existing coverage theorem level10 determine the scope.
"""
from collections import Counter
from lean_shapes import precompute, points, ring, real_cells
from lean_five import chunks, onstock, combine
from lean_centre12 import check, save
from lean_sixteen import header


def hand(P):
    n=len(P)
    a=sum(x for x,y in P)
    b=sum(y for x,y in P)
    def sq(x,y):
        return x*x-y*y,y*(2*x+y)
    u,v=map(sum,zip(*(sq(*sq(n*x-a,n*y-b)) for x,y in P)))
    return u*v*(u+v)


def begin(*imports):
    return [s.replace('lean_sixteen', 'lean_mirror_ten') for s in header(*imports)]


def emit(name,lines):
    save('lean_mirror_ten',name,lines)


def main():
    cores = precompute(10)[10]
    assert len(cores)==596
    tally=Counter()
    names=[]
    proofs=[]
    for j,bunch in chunks(list(chunks(cores)),5):
        name=f'TiltTen{j}'
        deps=['ReflectLane','Pool10']
        a=[]
        for _,(t,items) in bunch:
            thms=[]
            for i,B in items:
                theorem=f'tilt_case_{i}'
                thms.append(theorem)
                a.append(f'theorem {theorem} : ReflectCore {points(B)} := by')
                if hand(B):
                    tally['core']+=1
                    a+=['  exact blocked_core (by decide +kernel) (by decide +kernel)','']
                    continue
                part=f'TenPart{t}'
                if part not in deps:
                    deps.append(part)
                a+=['  intro _', f'  refine ⟨_,_,_,run10_{i},?_,?_,?_⟩']
                for r in (0,2,1):
                    U=ring(B)[r::3]
                    if sum(e%2 for _,e in U)==5:
                        tally['even']+=1
                        a+=['  · exact fun _ _ _ => by decide +kernel']
                    elif hand(real_cells(B,U)):
                        tally['full']+=1
                        a+=['  · exact blocked_row (by decide +kernel) (by decide +kernel)']
                    else:
                        tally['colour']+=1
                        a+=['  · exact wrong_tint (by decide +kernel)']
                a+=['']
            proof=f'tilts{t}'
            proofs.append(proof)
            a += [f'theorem {proof} : OnStock ReflectCore pool10part{t} :=',
                  '  '+onstock(thms),'']
        emit(name,begin(*deps)+a)
        names.append(name)
    assert tally==dict(core=569,even=39,full=37,colour=5)
    a=begin(*names)
    a+=['theorem mirror_cores : OnStock ReflectCore pool10 :=','  '+combine(proofs)]
    emit('TiltedCores',a)


if __name__=='__main__':
    check(main)
