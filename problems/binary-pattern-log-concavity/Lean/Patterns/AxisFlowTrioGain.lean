import Patterns.AxisFlowTrioScore

/-!
# A stronger lower bound at width three

The diagonal and horizontal estimates have the same
fixed-degree product. Eliminating it leaves an explicit
lower bound depending only on the score and activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv RowNewton

variable {p k r s i j n a b t u d K P : ℕ} {e : Bool} {Z z x y w A B C M L D : ℝ}
  {m : Model Z} {c : Center}

namespace Trio

def bound (k : ℕ) (z : ℝ) := ((k:ℝ)+1)/((k:ℝ)+2)-z/divisor k

theorem scalar (hk : 4 ≤ k) (hs : 1 ≤ s) (hu : s ≤ k+1) (hz : 0 ≤ z)
    (ha : 0 ≤ A) (hb : 0 < B)
    (hc : ((s:ℝ)+1)*A ≤ (s:ℝ)*M) (hf : -z*B^2 ≤ fee k*(B^2-M)) :
    bound k z ≤ ((k:ℝ)+1)*(1-A/B^2) := by
  have hd := divisor_pos k
  rw [bound,show 1-A/B^2=(B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne']]
  field_simp
  linarith only [score_error hk hz hf,
    mul_le_mul_of_nonneg_left (diagonal_score hs hu ha hc)
      (show 0 ≤ divisor k*((k:ℝ)+1) by positivity)]

theorem gain (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r-1+s ≤ n)
    (hu : 0 < value m n r s) :
    bound k m.z ≤ ((k:ℝ)+1)*(1-
      value m n (r-1) (s-1)*value m n (r+1) (s+1)/value m n r s^2) :=
  scalar hk (by omega) hs m.hz
    (mul_nonneg (Fibre.row_nn _ _ _ _ _ _) (Fibre.row_nn _ _ _ _ _ _)) hu
    (RowNewton.diagonal (by omega) (by omega) hl hn hu)
    (error hz he hk hr hl)

end Trio

end Patterns.Weighted.AxisFlow
