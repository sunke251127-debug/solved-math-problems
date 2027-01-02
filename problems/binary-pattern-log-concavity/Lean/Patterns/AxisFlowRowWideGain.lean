import Patterns.AxisFlowRowWideError

/-!
# A length comparison up to twice the score plus one

After the fixed-degree estimate, a comparison with
parameter no larger than twice the score plus one
suffices for a strict gap at the second cutoff.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem score_gain {M : ℝ} (hz : 1 ≤ z) (hb : 0 < B) (hu : 0 ≤ u)
    (ht : u ≤ 2*(k:ℝ)+1) (hc : (u+1)*A ≤ u*M)
    (hf : -z*B^2 ≤ 6*((k:ℝ)+1)*(B^2-M)) :
    (2-z)/3 < ((k:ℝ)+1)*(1-A/B^2) := by
  have hm : 0 < 6*((k:ℝ)+1)-4*(u+1)+(u+2)*z := by
    linarith only [ht,mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ u+2)]
  rw [show 1-A/B^2=(B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],
    ← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ u+1 by positivity)
  linarith only [mul_pos hm (sq_pos_of_pos hb),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 6*((k:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left hf hu]

theorem gain {e : Bool} (h : Certified p m.z) (hp : 4 ≤ p)
    (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hrk : r ≤ k+1) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r-1+s ≤ n)
    (hu : 0 < entryAt m p n r s) :
    (2-m.z)/3 < ((k:ℝ)+1)*(1-
      entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)/entryAt m p n r s^2) := by
  exact score_gain hz hu (by positivity) (by linarith : 2*(k:ℝ) ≤ 2*k+1)
    (h.diagonal (by omega) (by omega) hs hrk (by omega) (by omega) hl hn hu)
    (fixed_error h.smooth hp hz he hk hr hl)

end WideRow

end Patterns.Weighted.AxisFlow
