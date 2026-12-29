import BoxJoin
import SpinStep98

/-! A 35-cell repeat yields an arm in the right upper quadrant at either starting socket. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
variable {z x y : ℤ}

abbrev putPose (x y : ℤ) : Pose := ⟨(x-1,y-1),0,true⟩
def socket (x y : ℤ) := port.image (putPose x y).map

theorem put_xy (x y : ℤ) (p : Pt) :
    (putPose x y).map p=(x-1+p.2,y-1+p.1) := by rfl

structure Tail (x y z : ℤ) (X : Finset Pt) (n : ℕ) : Prop where
  cost : BranchCredit (socket x y) X true (4*n)
  size : X.card=35*n
  space : sector z X
  line : ∀ p ∈ X, x+y+2≤p.1+p.2

theorem tail_exists (m : 1≤n) (h : 1≤x) (u : z+4≤x+2*y) :
    ∃ X, Tail x y z X n := by
  obtain ⟨X,b,r⟩ := Grow.SpinStep98.step.raised_arms Grow.SpinStep98.seed
    (by unfold raised;decide +kernel) m
  let g := putPose x y
  refine ⟨X.image g.map,?_,?_,?_,?_⟩
  · have w := g.chart.branch_map b.fee
    rw [funext g.action,Nat.add_zero] at w
    exact w
  · rw [card_image_of_injective _ g.injective,b.span]
    omega
  · intro p v
    obtain ⟨q,d,rfl⟩ := mem_image.mp v
    have := b.near q d
    have := r q d
    rw [show g=putPose x y from rfl,put_xy]
    omega
  intro p v
  obtain ⟨q,d,rfl⟩ := mem_image.mp v
  have := b.near q d
  rw [show g=putPose x y from rfl,put_xy]
  omega

theorem Tail.safe (b : Tail x y z X n)
    (a : ∀ p ∈ A, p.1+p.2≤x+y) : Apart A X := by
  intro p m q d e
  have := a p m
  have := b.line q d
  have := gap e
  omega

structure SimpleCenter (A : Finset Pt) (k : ℕ) (y z : ℤ) : Prop where
  pack : MultiCredit A (four z (socket 3 y)) k ((35*k-14)/4)
  sym : symmetric z A
  space : z+4≤3+2*y
  line : ∀ p ∈ A \ socket 3 y, p.1+p.2≤3+y

def Attained (k : ℕ) := ∃ C, Optimal C k ∧ TwoAxes C

theorem SimpleCenter.long (a : SimpleCenter A k y z) (p : 1≤n) (h : 2≤k) :
    Attained (k+16*n) := by
  obtain ⟨X,w⟩ := tail_exists p (by decide : (1:ℤ)≤3) a.space
  have c := box_exists (fixed:=false) a.pack a.sym w.cost w.size (w.safe a.line)
    w.space (by omega) (by rw [(main_result.2.2 _ (by omega)).1];omega)
  rw [show k+4*(4*n)=k+16*n by omega] at c
  exact c

end Hex.Honey.FourArms
