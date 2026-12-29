"""Order nine with a three-way terminal. Check the two empty cases,
coalesce the reflected central layouts, and count the four families.
"""
import argparse
from lean_pivots import (info, arms, frame_name, header, end_file, SAVED,
                         FOLDER, OPTIONS)
from lean_long_frames import mask, combine
from lean_wing_caps import turn, bump, pose, closed, port, points, arr, seat
from lean_catalogue8 import match, transforms
from lean_joint_frames import token
from lean_wide_groups import prove_distinct
from lean_wide_frames import glue
from lean_coverage8 import inclusion

FRAMES=[f'Cards9c{i}p01' for i in range(1,5)]


def dead(j):
    name=f'Empty9c{j}'
    H=frame_name(j)+'.cells'
    C,S,_=info(j)
    out=header(frame_name(j),'PairTurns','TailsW')+OPTIONS+[f'namespace {name}']
    both=[]
    for u,s in enumerate(S):
        rem=[p for p in C if p not in port(*s)]
        blocks=[turn(x,s) for x in arms()]
        hit=[bump(rem,x) for x in blocks]
        chosen=[i for i,h in enumerate(hit) if not h]
        X=[blocks[i] for i in chosen]
        both.append(X)
        marks=[r or f'.save {chosen.index(i)}' for i,r in enumerate(hit)]
        out+=[f'def site{u} : Seat := {seat(s)}']
        if j==0 and u==1:
            break
        rows=[f'⟨{points(x)},{i},{mask(x)},{mask(closed(x))}⟩' for i,x in enumerate(X)]
        out+=[f'def trace{u} : List Mark := {arr(marks)}',
              f'def panes{u} : List Panel := ['+',\n  '.join(rows)+']','',
              f'theorem screen{u} : Accepts {H} site{u} branchW panes{u} :=',
              f'  accepts_of trace{u} (by decide +kernel)','']
    out+=['']
    stmt=f'theorem cover (Z : Stock) : JoinsAt Z {H} site0 site1 branchW branchW := by'
    if j==0:
        assert not both[0]
        out+=[stmt,'  intro X m p','  obtain ⟨_,h,_⟩ := screen0 X m p','  contradiction']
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
    out+=[ 'namespace PivotList',
           'def family := '+' ++ '.join(n+'.family' for n in names),
           'def keys := '+' ++ '.join(n+'.keys' for n in names),
           'def bins := '+glue(names),'',
           'theorem all_rows : PivotBook family 9 keys bins 5561 :=',
           '  '+combine(names,'add','witness'),'','end PivotList','']
    end_file('Collected9',out)
    out=header('Collected9')+OPTIONS+['namespace PivotList','']
    out+=prove_distinct()
    out+=['end PivotList','']
    end_file('Distinct9',out)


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
                U=T[::-1] if reverse else T
                if all(match(p,q,f) for p,q in zip(U,S)):
                    return i,reverse,f,T
    raise KeyError((j,flip))


def cover():
    out=header('NonaCover','NonaCount','Empty9c0','Empty9c5','Distinct9','PairTurns')
    out+=['set_option maxRecDepth 50000','set_option maxHeartbeats 72000000','',
          'namespace PivotList','']
    for j,n in enumerate(FRAMES,1):
        out+=[f'private theorem chart{j} : JoinsAt family {frame_name(j)}.cells',
              f'    Tray9c{j}p0.site Tray9c{j}p1.site branchW branchW :=',
              f'  {n}.cover.mono fun _ m => '+inclusion(j-1,len(FRAMES)),'']
    out+=['theorem all_layouts : ∀ R ∈ tripods, NineLayout family R := by',
          '  intro R m',
          '  simp only [tripods,List.mem_cons,List.not_mem_nil,or_false] at m',
          '  rcases m with '+'|'.join(['rfl']*22)]
    for j in range(11):
        for flip in (False,True):
            i,r,f,T=canonical(j,flip)
            a,b=T[::-1] if r else T
            proof=f'chart{i}' if 1<=i<=4 else f'(Empty9c{i}.cover family)'
            if r:
                proof+='.reversed'
            out+=[f'  · exact ⟨{frame_name(i)}.cells,{seat(a)},{seat(b)},{pose(f)},',
                  f'      by decide +kernel,by decide +kernel,by decide +kernel,{proof}⟩']
    out+=['','theorem coverage (A : Finset Pt) (a : Optimal A 9) (t : HasTriple A) : Within family A :=',
          '  cover_ternary_nine all_layouts a t','',
          'theorem complete : family.length=5561 ∧',
          '    Represents (TripleOptimum 9) (fun i : Fin family.length => (family.get i).toFinset) :=',
          '  all_rows.catalogue unique (by decide) coverage','',
          'theorem count : CountsClasses (TripleOptimum 9) 5561 := by',
          '  have g (n : ℕ) (h : family.length=n) : CountsClasses (TripleOptimum 9) n := by',
          '    subst n','    exact ⟨_,complete.2⟩','  exact g 5561 complete.1','',
          'theorem count_iff (n : ℕ) : CountsClasses (TripleOptimum 9) n ↔ n=5561 :=',
          '  ⟨fun t => t.unique count,fun e => e.symm ▸ count⟩','',
          'end PivotList','']
    end_file('NonaResult',out)


def generate(write):
    dead(0)
    dead(5)
    collect()
    cover()
    for n,s in SAVED.items():
        s=s.replace('lean_five.py','lean_pivot_groups.py')
        path=FOLDER/'twelve'/(n+'.lean')
        if write:
            path.write_text(s,encoding='utf8',newline='\n')
        assert path.read_text(encoding='utf8')==s,n
    print(len(SAVED),'modules: two excluded frames, four surviving frames, exact count.')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    generate(parser.parse_args().write)
