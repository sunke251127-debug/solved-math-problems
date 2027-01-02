import Patterns.AxisFlowStemLoss

/-!
# Two comparisons that need no further length information

An even row without the boundary has nonnegative defect.
For a marked odd row the diagonal factor and a slope of
one half suffice.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}
variable {A B M : ℝ}

namespace Stem

theorem line_half (hz : 1 ≤ z) : Third.target z < 1-(z-1)/2 := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ z=1+v := ⟨z-1,by linarith,by ring⟩
  unfold Third.target
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem drop_room (ht : 1 ≤ t) (ha : 0 ≤ A)
    (hd : ((s:ℝ)+1)*((t:ℝ)+1)*A ≤ (s:ℝ)*t*M) :
    ((s:ℝ)+1)*A ≤ (s:ℝ)*M := by
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) from Nat.cast_pos.mpr ht)
  linarith only [hd,mul_nonneg (show 0 ≤ (s:ℝ)+1 by positivity) ha]

theorem free_gain (hz : 1 ≤ z) (hk : 4 ≤ k) (hs : s ≤ k+1)
    (hb : 0 < B) (hc : ((s:ℝ)+1)*A ≤ (s:ℝ)*M) (hf : 0 ≤ B^2-M) :
    Third.target z < ((k:ℝ)+1)*(1-A/B^2) :=
  Third.score_gain hk hs hz hb hc (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans hz)) (sq_nonneg B))
    (mul_nonneg (by positivity) hf))

theorem marked_gain (hz : 1 ≤ z) (hb : 0 < B)
    (hc : ((k:ℝ)+1)*A ≤ (k:ℝ)*M)
    (hf : -(z-1)*B^2 ≤ 2*(k:ℝ)*(B^2-M)) :
    Third.target z < ((k:ℝ)+1)*(1-A/B^2) := by
  apply (line_half hz).trans_le
  rw [show 1-A/B^2=(B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hc,hf]

end Stem

end Patterns.Weighted.AxisFlow
