import SpecialMotion
import JointExtra
import StripOutput
import WideSpan

/-! Actual joint witnesses. The minimum exponent, the mass and
the two extreme coefficients use the same physical certificate. -/
namespace Hex.Honey.Charge
open Polynomial
variable {A : Finset Pt} {l r n i j : ℕ}

noncomputable def recordAt (l r : ℕ) (j : ℕ) := (X^height l r * moved l r (X : ℕ[X])).coeff j

theorem record_support (l r j : ℕ) : 0<recordAt l r j ↔
    height l r ≤ j ∧ j ≤ height l r+(3+5*(l+1+r)) := by
  rw [recordAt,coeff_X_pow_mul']
  have a := moved_span l r
  split
  next h =>
    by_cases b : j-height l r ≤ 3+5*(l+1+r)
    · exact iff_of_true (a.pos _ b) (by omega)
    rw [a.zero _ (by omega)]
    omega
  omega

theorem record_extreme (l r : ℕ) :
    recordAt l r (height l r)=bottom l r ∧
    recordAt l r (height l r+(3+5*(l+1+r)))=2*4^(l+1+r) := by
  constructor
  · rw [recordAt,coeff_X_pow_mul',if_pos le_rfl,tsub_self,moved_zero]
  rw [recordAt,add_comm (height l r),coeff_X_pow_mul]
  exact (moved_span l r).last

theorem moved_witness (l r : ℕ) :
    ∃ A, JointOptimal A (height l r) ∧ frequency A=recordAt l r := by
  obtain ⟨P,a,b⟩ := Special.motion l r
  obtain ⟨A,e,c,h,y⟩ := physical a.disk a.pm
  obtain ⟨g,w⟩ := b.read a e
  refine ⟨A,⟨⟨h,y,?_,?_⟩,?_⟩,funext w⟩
  · apply forcing_of_bins
    · rw [w]
      exact (record_support l r _).mpr ⟨le_rfl,Nat.le_add_right ..⟩
    intro i m
    rw [w]
    exact Nat.eq_zero_of_not_pos fun p => (not_le.mpr m) ((record_support l r i).mp p).1
  · rw [c,height,lengthOf,formula]
    have := ceil_formula (show 3≤4*(l+1+r)+4 by omega)
    omega
  rw [g,height,J_extra]

noncomputable def pattern (n j : ℕ) := recordAt (n-1-j) j
def low (n j : ℕ) := bottom (n-1-j) j

theorem example_at (p : 0<n) (h : j≤n/2) :
    ∃ A, JointOptimal A (4*n+4) ∧ frequency A=pattern n j := by
  simpa only [pattern,height,show n-1-j+1+j=n by omega] using moved_witness (n-1-j) j

theorem low_at (p : 0<n) (h : j≤n/2) : pattern n j (4*n+4)=low n j := by
  simpa only [pattern,low,height,show n-1-j+1+j=n by omega] using (record_extreme (n-1-j) j).1

theorem low_drop (h : j+1≤n/2) :
    low n j=low n (j+1)+16^(j+1)*least 0 (n-2-2*j) := by
  unfold low
  rw [← show n-2-2*j+j+1=n-1-j by omega,← show n-2-2*j+j=n-1-(j+1) by omega]
  exact bottom_step _ _

theorem low_descends (d : i<j) (h : j≤n/2) : low n j<low n i := by
  induction j,d using Nat.le_induction with
  | base =>
    rw [low_drop h]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) (pos_least _))
  | succ j g ih =>
    apply lt_trans _ (ih (by omega))
    rw [low_drop h]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) (pos_least _))

end Hex.Honey.Charge
