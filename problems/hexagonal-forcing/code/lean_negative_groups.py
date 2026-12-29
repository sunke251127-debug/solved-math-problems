"""From 22 ordered placements to the seven nonempty families of
negative-incidence optima at order ten. Lean checks every discard,
canonical relocation, key and count.
"""
import argparse
from lean_pivots import info, frame_name, header, end_file, SAVED, FOLDER, OPTIONS
from lean_negative_arms import names, sides
from lean_negative_frames import ARCS, tray
from lean_long_frames import mask, combine
from lean_wing_caps import turn, bump, pose, closed, port, points, arr, seat
from lean_catalogue8 import match, transforms
from lean_joint_frames import token
from lean_wide_groups import key_parts
from lean_wide_frames import glue
from lean_coverage8 import inclusion

FRAMES=[f'Cards10c{i}p{u}{1-u}' for i,u in ARCS]


def dead(j,w):
    name=f'Empty10c{j}p{w}'
    H=frame_name(j)+'.cells'
    C,S,_=info(j)
    out=header(frame_name(j),'PairTurns','ForksY')+OPTIONS+[f'namespace {name}']
    both=[]
    for u,s in enumerate([S[w],S[1-w]]):
        L=sides(bool(u))
        rem=[p for p in C if p not in port(*s)]
        blocks=[turn(x,s) for x in L]
        hit=[bump(rem,x) for x in blocks]
        chosen=[i for i,h in enumerate(hit) if not h]
        X=[blocks[i] for i in chosen]
        both.append(X)
        marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
        out+=[f'def site{u} : Seat := {seat(s)}']
        rows=[f'⟨{points(x)},{i},{mask(x)},{mask(closed(x))}⟩' for i,x in enumerate(X)]
        out+=[f'def trace{u} : List Mark := {arr(marks)}',
              f'def panes{u} : List Panel := ['+',\n  '.join(rows)+']','',
              f'theorem screen{u} : Accepts {H} site{u} {names(bool(u))[0]} panes{u} :=',
              f'  accepts_of trace{u} (by decide +kernel)','']
    stmt=f'theorem cover (Z : Stock) : JoinsAt Z {H} site0 site1 branch6 branchY := by'
    if not both[0]:
        out+=[stmt,'  intro X m p','  obtain ⟨_,h,_⟩ := screen0 X m p','  contradiction']
    elif not both[1]:
        out+=[stmt,'  intro _ _ _ Y m p','  obtain ⟨_,h,_⟩ := screen1 Y m p','  contradiction']
    else:
        L,R=both
        plan=[arr(token(x,y) for y in R) for x in L]
        assert all(bump(x,y) for x in L for y in R)
        out+=['def collisions : List (List (ℕ × ℕ)) := [','  '+',\n  '.join(plan)+']','',
              'private theorem blocked : certified panes0 panes1 collisions=true := by',
              '  decide +kernel','',
              f'private theorem never : layouts false {H} panes0 panes1=[] := by',
              '  decide +kernel','',stmt,
              f'  have m : CanSwap false {H} panes0 panes1 := by intro h;contradiction',
              '  have p := JoinsAt.of_matrix screen0 screen1 blocked m',
              '  rw [never] at p',
              '  exact p.mono (by simp)']
    out+=['',f'end {name}','']
    end_file(name,out)


def collect():
    names=FRAMES
    out=header(*names)+OPTIONS
    out+=[ 'namespace SignedList',
           'def family := '+' ++ '.join(n+'.family' for n in names),
           'def keys := '+' ++ '.join(n+'.keys' for n in names),
           'def bins := '+glue(names),'',
           'theorem all_rows : NegativeBook family keys bins 1950 :=',
           '  '+combine(names,'add','witness'),'','end SignedList','']
    end_file('Collected10',out)
    key_parts('Distinct10','Keys10p','Collected10','SignedList',1)


def canonical(j,flip):
    C,S,_=info(j)
    if flip:
        S=S[::-1]
    for i in range(6):
        H,T,_=info(i)
        for f in transforms(H,set(C)):
            if f[0]!=(0,0) or f[1]!=0:
                continue
            for reverse in (False,True):
                if i==1 and reverse:
                    continue
                U=T[::-1] if reverse else T
                if all(match(p,q,f) for p,q in zip(U,S)):
                    return i,reverse,f,T
    raise KeyError((j,flip))


def cover():
    out=header('DuoCover','DuoBoard','DoubleMenu','Distinct10',
               *(f'Empty10c{j}p{w}' for j in [0,5] for w in [0,1]))
    out+=['set_option maxRecDepth 50000','set_option maxHeartbeats 72000000','',
          'namespace SignedList','']
    for pos,((j,u),n) in enumerate(zip(ARCS,FRAMES)):
        x=tray(j,u,False)
        y=tray(j,1-u,True)
        out+=[f'private theorem chart{j}p{u} : JoinsAt family {frame_name(j)}.cells',
              f'    {x}.site {y}.site branch6 branchY :=',
              f'  {n}.cover.mono fun _ m => '+inclusion(pos,len(FRAMES)),'']
    out+=['theorem all_layouts : ∀ R ∈ tripods, TenLayout branchY family R := by',
          '  intro R m',
          '  simp only [tripods,List.mem_cons,List.not_mem_nil,or_false] at m',
          '  rcases m with '+'|'.join(['rfl']*22)]
    for j in range(11):
        for flip in (False,True):
            i,r,f,T=canonical(j,flip)
            a,b=T[::-1] if r else T
            v=int(r)
            assert i in (0,5) or (i,v) in ARCS
            proof=f'chart{i}p{v}' if 1<=i<=4 else f'(Empty10c{i}p{v}.cover family)'
            out+=[f'  · exact ⟨{frame_name(i)}.cells,{seat(a)},{seat(b)},{pose(f)},',
                  f'      by decide +kernel,by decide +kernel,by decide +kernel,{proof}⟩']
    out+=['','theorem coverage (A : Finset Pt) (a : NegativeTen A) : Within family A :=',
          '  cover_negative_ten Doubles.menu all_layouts a','',
          'theorem complete : family.length=1950 ∧',
          '    Represents NegativeTen (fun i : Fin family.length => (family.get i).toFinset) :=',
          '  all_rows.catalogue unique coverage','',
          'theorem count : CountsClasses NegativeTen 1950 := by',
          '  have g (n : ℕ) (h : family.length=n) : CountsClasses NegativeTen n := by',
          '    subst n','    exact ⟨_,complete.2⟩','  exact g 1950 complete.1','',
          'theorem count_iff (n : ℕ) : CountsClasses NegativeTen n ↔ n=1950 :=',
          '  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩','',
          'end SignedList','']
    end_file('DuoResult',out)


def generate(write):
    for j in [0,5]:
        for u in [0,1]:
            dead(j,u)
    collect()
    cover()
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_negative_groups.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules, 4 impossible placements, 7 survivors, exact count')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
