import PostJ6B
import PostJ6C
import PostJ8A

/-! Pin the longer end at A. The short end can sit in position B
(false) or C (true). Indices always start at zero. -/
namespace Hex.Honey.Grow.Plan8
open Finset
set_option maxHeartbeats 2000000

abbrev Choice := Bool × Fin 12 × Fin 4

def shorter (c : Bool) : Stock := if c then sideJ6C else sideJ6B

theorem shorter_length (c : Bool) : (shorter c).length=4 := by cases c <;> rfl

def left (i : Fin 12) : List Pt := sideJ8A.get i
def right (c : Bool) (j : Fin 4) : List Pt := (shorter c).get (j.cast (shorter_length c).symm)

def diagram (p : Choice) :=
  hubCells.toFinset ∪ (left p.2.1).toFinset ∪ (right p.1 p.2.2).toFinset

def allowed (p : Choice) : Bool :=
  let i := p.2.1.val
  let j := p.2.2.val
  !p.1 || i==0 || i==2 || (i<9 && j != 1) || (i==9 && j==3) || (i==11 && 2≤j)

def collision (i j : ℕ) : ℕ × ℕ :=
  if i=9 then [(10,18),(20,1),(7,18)][j]?.getD (0,0)
  else if i=10 then [(7,14),(20,1),(1,14),(1,14)][j]?.getD (0,0)
  else if i=11 then [(11,19),(22,0)][j]?.getD (0,0)
  else ([0,17,0,12,5,2,12,5,2][i]?.getD 0,17)

theorem blocked : ∀ p : Choice, allowed p=false →
    let w := collision p.2.1 p.2.2
    bump (left p.2.1) (right p.1 p.2.2) w.1 w.2=true := by decide +kernel

theorem restrict (p : Choice) (h : Apart (left p.2.1).toFinset (right p.1 p.2.2).toFinset) :
    allowed p=true := by
  by_contra! m
  have v : allowed p=false := by simpa using m
  exact bumped (blocked p v) h

abbrev Design := {p : Choice // allowed p=true}

theorem plan_count : Fintype.card Design=80 := by decide +kernel

theorem plan_split :
    Fintype.card {p : Choice // allowed p=true ∧ p.1=false}=48 ∧
    Fintype.card {p : Choice // allowed p=true ∧ p.1=true}=32 := by decide +kernel

end Hex.Honey.Grow.Plan8
