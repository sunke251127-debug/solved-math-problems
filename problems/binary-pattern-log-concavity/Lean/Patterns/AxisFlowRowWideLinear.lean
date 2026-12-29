import Patterns.AxisFlowRowLinear
import Patterns.AxisFlowRowWideWords

/-!
# Two diagonal parameters at the second cutoff

For weights at least two the larger parameter 4k+1 suffices
as soon as the same-degree error admits coefficient eight.
For weights at least one use the first comparison instead.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WideRow

theorem high_gain {M : ℝ} (hz : 2 ≤ z) (hb : 0 < B) (hu : 0 ≤ u)
    (ht : u ≤ 4*(k:ℝ)+1) (hc : (u+1)*A ≤ u*M)
    (hf : -z*B^2 ≤ 8*((k:ℝ)+1)*(B^2-M)) :
    (2-z)/3 < ((k:ℝ)+1)*(1-A/B^2) := by
  have hm : 0 < 24*((k:ℝ)+1)-16*(u+1)+(5*u+8)*z := by
    linarith only [ht,mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 5*u+8)]
  rw [show 1-A/B^2=(B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],
    ← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ u+1 by positivity)
  linarith only [mul_pos hm (sq_pos_of_pos hb),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*((k:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left hf hu]

theorem rate_gain {e : Bool} (h : AtRate 2 p m.z ∨ 2 ≤ m.z ∧ AtRate 4 p m.z)
    (hp : 5 ≤ p)
    (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ)) (hk : 4 ≤ k)
    (hr : k ≤ r) (hrk : r ≤ k+1) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r-1+s ≤ n)
    (hu : 0 < entryAt m p n r s) :
    (2-m.z)/3 < ((k:ℝ)+1)*(1-
      entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)/entryAt m p n r s^2) := by
  rcases h with h|⟨hw,h⟩
  · have hd := h.diagonal (by omega) (by decide) hs hrk (by omega) (by omega) hl hn hu
    norm_num only [Nat.cast_ofNat] at hd
    exact score_gain hz hu (by positivity) (le_refl (2*(k:ℝ)+1)) hd
      (fixed_error h.smooth (by omega) hz he hk hr hl)
  have hd := h.diagonal (by omega) (by decide) hs hrk (by omega) (by omega) hl hn hu
  norm_num only [Nat.cast_ofNat] at hd
  have ha : 5*(8:ℝ) ≤ 8*(p:ℝ) := by
    have hx : 5 ≤ (p:ℝ) := by exact_mod_cast hp
    linarith only [hx]
  exact high_gain hw hu (by positivity) (le_refl (4*(k:ℝ)+1)) hd
    (scaled_error h.smooth (by omega) (by norm_num) ha hz he hk hr hl)

end WideRow

end Patterns.Weighted.AxisFlow
