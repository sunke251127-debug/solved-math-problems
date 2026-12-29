import RangeMoves

/-! Exact directional endpoints of any positive number of the same 35-cell steps. -/
namespace Hex.Honey.FourArms
open Finset ThreeArms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A S T U X Y Z : Finset Pt} {k l n : ℕ}
variable {v p q : Pt}
open RangeProof Grow

theorem measured_branch (m : 1≤n) :
    ∃ X, Branch X n 0 ∧ Bounds X (-1) (2+2*n) 3 (3+11*n) 4 (3+13*n) := by
  have L : Bounds SpinStep98.side.toFinset (-1) 4 3 14 4 16 := by
    unfold Bounds Ends
    decide +kernel
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact ⟨_,SpinStep98.seed,L⟩
    obtain ⟨Y,r,b⟩ := ih (by omega)
    refine ⟨_,SpinStep98.step.attach r,?_⟩
    have v := L.join (b.translate ((2,11) : Pt))
    simp only at v
    convert v using 1 <;> omega

def Measure (X : Finset Pt) (x y : ℤ) (n : ℕ) :=
  Bounds X (x+2) (x+2+11*n) (y-2) (y+1+2*n) (x+y+2) (x+y+1+13*n)

variable {z x y : ℤ}

theorem measured_tail (m : 1≤n) (h : 1≤x) (u : z+4≤x+2*y) :
    ∃ X, Tail x y z X n ∧ Measure X x y n := by
  obtain ⟨X,b,r⟩ := measured_branch m
  let g := putPose x y
  have w : Measure (X.image g.map) x y n := by
    unfold Measure
    convert r.socket_map x y using 1 <;> omega
  refine ⟨_,⟨?_,?_,?_,?_⟩,w⟩
  · have v := g.chart.branch_map b.fee
    rw [funext g.action,Nat.add_zero] at v
    exact v
  · rw [card_image_of_injective _ g.injective,b.span]
    omega
  · unfold Measure at w
    intro p t
    have := w.limits p t
    omega
  unfold Measure at w
  intro p t
  exact (w.limits _ t).2.2.2.2.1

end Hex.Honey.FourArms
