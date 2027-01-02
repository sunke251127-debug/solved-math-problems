import Patterns.AxisFlowUnaryCombine

/-!
# Locating the three leading indices from support

A nonzero right neighbor ensures that its first
possible matching fits. Translating the index back
two rows increases the number of singles by six.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem unary_indices (hp : c.p=1) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : z ≤ 1187800) (hn : 2*c.n ≤ 3*c.k+6000)
    (hv : 0 < c.row z (c.k+1)) :
    ∃ d j : ℕ, c.n+d=degreeAt c (c.k-1) ∧
      c.k+1+rowShift c-boundary c=2*(d+4)+j ∧ j ≤ 6000 := by
  obtain ⟨hl,_,ha,hb⟩ := neighbors_degree c
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  let d := degreeAt c (c.k-1)-c.n
  have he : c.n+d=degreeAt c (c.k-1) := by omega
  let r := c.k+1+rowShift c-boundary c
  have h₀ : r ≤ 2*(d+4)+6000 := by unfold r; omega
  have hu := (unary_at hp hk hz ht (i:=c.k+1) (by omega) le_rfl
    (d:=d+4) (by omega) (by unfold r at h₀; omega)).2
  have hh : 2*(d+4) ≤ r := by
    by_contra! hf
    have hx : (r-(d+4)).choose (d+4) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    change (1-1/5000)*c.row z (c.k+1) ≤ unaryLead z r (d+4) at hu
    rw [unaryLead,hx,Nat.cast_zero,mul_zero] at hu
    linarith only [hv,hu]
  exact ⟨d,r-2*(d+4),he,by change r=2*(d+4)+(r-2*(d+4)); omega,by omega⟩

end Patterns.Weighted.AxisFlow
