"""Construct certificates for all minimal tests and all minimal obstructions."""
from collections import Counter
from decks10 import census, bits, pos, subset, minimal, firsts, ROWS
from lean_sections import section, atlas, seq, vec
from lean_centre12 import check, OUTPUT


def emit(name,imports,body):
    section(name,imports,('namespace Panels\nset_option maxRecDepth 24000\n\n'
                          +body.strip()+'\n\nend Panels'),38000000)
    OUTPUT[name]=OUTPUT[name].replace('code/lean_sections.py','code/lean_decks.py')


def table(seq0):
    return seq((vec(subset(x)) for x in seq0),',\n  ')


def diagram(fail,win,size):
    """A leaf resolves the question before any unassigned bits are read."""
    def rec(y,n):
        for i,b in enumerate(fail):
            if b&n==b:
                return f'.drop {i//31} {i%31}'
        for i,w in enumerate(win):
            if w&y==w:
                return f'.keep {i//size} {i%size}'
        f=minimal(x&~n for x in fail if not x&y)
        z=min(f,key=int.bit_count)
        def weight(a):
            return sum((8>>(x.bit_count()-3)) if x.bit_count()>2 else 12
                       for x in f if x&a)
        k=max(bits(z),key=weight)
        assert k and not k&(y|n)
        return f'.branch {pos(k)} ({rec(y|k,n)})\n      ({rec(y,n|k)})'
    return rec(0,0)


def losses(F):
    from decks10 import spare, dual
    G=spare(F)
    W=dual(G)
    assert len(G)==45 and len(W)==89
    size=18
    emit('DeckSpots',['DeckBars','DeckRepair'],f"""
def hazards : Bundle := [{table(G[:31])},{table(G[31:])}]
def risks := hazards.flatten

theorem forward_one : Includes (tighten obstacles) risks := by decide +kernel
theorem back_one : Includes risks (tighten obstacles) := by decide +kernel
theorem forward_two : Includes (tighten risks) letters := by decide +kernel
theorem back_two : Includes letters (tighten risks) := by decide +kernel
""")
    groups=[]
    names=[]
    for i,j in enumerate(range(0,len(W),size)):
        key='DeckSpare'+str(i)
        groups.append('robust'+str(i))
        names.append(key)
        emit(key,['DeckSpots'],f"""
def robust{i} : Tests := {table(W[j:j+size])}

theorem pass{i} : Serves risks robust{i} := by decide +kernel
""")
    tree=diagram(G,W,size)
    chain='pass0'
    for i in range(1,len(groups)):
        chain=f'Serves.append ({chain}) pass{i}'
    emit('DeckSpareAll',names,f"""
def shelves : Bundle := {seq(groups)}
def singles := shelves.flatten
def shortestSafe : Tests := {seq(vec(a) for a in firsts(W,set()))}

theorem sound_safe : Serves risks singles := by
  have p := {chain}
  exact p

def robustTree : Diagram :=
  {tree}

theorem robust_valid : robustTree.run hazards shelves [] []=true := by decide +kernel

theorem safe_order : Arranged singles :=
  ⟨fun _ h => (sound_safe _ h).1,by decide +kernel⟩
""")


def main():
    pairs,F,C=census()
    losses(F)
    sides=[a[-1] for a in atlas()]
    assert list(map(Counter,sides))==ROWS
    rows=seq((f'({vec(sides[pairs[d][0]])},{vec(sides[pairs[d][1]])},{vec(subset(d))})'
              for d in F),',\n  ')
    emit('DeckBars',['DeckBoth'],f"""
def bars : Bundle := [{table(F[:31])},{table(F[31:])}]
def obstacles := bars.flatten

def trials : List Trial := {rows}

theorem trials_valid : ∀ x ∈ trials, Sound [] x := by decide +kernel
theorem trials_complete : demands trials=obstacles := by decide +kernel
theorem bars_proper : NoSmaller obstacles := by decide +kernel
""")
    size=24
    names=[]
    sets=[]
    for j,k in enumerate(range(0,len(C),size)):
        name=f'DeckBatch{j}'
        names.append(name)
        sets.append(f'packet{j}')
        emit(name,['DeckBars'],f"""
def packet{j} : Tests := {table(C[k:k+size])}

theorem ok{j} : GoodRows obstacles packet{j} := by decide +kernel
""")
    chain='ok0'
    for i in range(1,len(sets)):
        chain=f'GoodRows.append ({chain}) ok{i}'
    emit('DeckChoices',names,f"""
def packets : Bundle := {seq(sets)}
def keys := packets.flatten

theorem sound_keys : GoodRows obstacles keys := by
  have p := {chain}
  exact p
""")
    D=diagram(F,C,size)
    print('branches',D.count('.branch'),'leaves',D.count('.drop')+D.count('.keep'))
    emit('DeckDiagram',['DeckChoices'],f"""
def choicesTree : Diagram :=
  {D}

theorem split_valid : choicesTree.run bars packets [] []=true := by
  decide +kernel

theorem duality : Dual obstacles keys :=
  Dual.of_diagram trials_valid trials_complete split_valid sound_keys bars_proper
""")
    ban=[2,20,46,55,59,72,81]
    first=seq(vec(a) for a in firsts(C,set(ban)))
    emit('DeckMin',['DeckDiagram','DeckMeasure'],f"""
def missing : List ℕ := {vec(ban)}
def shortest : Tests := {first}

theorem nine : Sharp 9 missing shortest :=
  duality.sharp_cases (by decide +kernel) (by decide +kernel)

theorem groups : Arranged obstacles ∧ Arranged keys :=
  duality.counted (by decide +kernel) (by decide +kernel)
""")


if __name__=='__main__':
    check(main)
