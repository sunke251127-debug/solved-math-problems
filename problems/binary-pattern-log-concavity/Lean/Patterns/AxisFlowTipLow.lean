import Patterns.AxisFlowTipTarget

/-!
# A common estimate for widths two and three

The factorial comparison at a fixed degree spends at most z/3
in either orientation. Keeping the constant 7/9 suffices for the
third odd reference.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer

variable {p k s n a b i j q w u v t d r l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}
variable {Z : ℝ} {m : Model Z}

namespace Third

theorem score_gain {H' : ℝ} (hk : 4 ≤ k) (hs : s ≤ k+1) (hz : 1 ≤ z)
    (hb : 0 < B) (hc : ((s:ℝ)+1)*A ≤ (s:ℝ)*H')
    (hf : -z*B^2 ≤ 3*((k:ℝ)+1)*(B^2-H')) :
    target z < ((k:ℝ)+1)*(1-A/B^2) := by
  have hl : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (s:ℝ) ≤ k+1 := by exact_mod_cast hs
  have hm : 0 < 9*((k:ℝ)+1)-7*(s+1)+3*z := by linarith
  apply (line hz).trans_lt
  rw [show 1-A/B^2 = (B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s:ℝ)+1 by positivity)
  linarith only [mul_pos hm (sq_pos_of_pos hb),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*((k:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) s)]

open Fibre in
theorem two_gain {e : Bool} (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r+s+1 ≤ n)
    (hu : 0 < fixed m n r s) :
    target m.z < ((k:ℝ)+1)*(1-
      fixed m n (r-1) (s-1)*fixed m n (r+1) (s+1)/fixed m n r s^2) := by
  have hf := fixed_error hz he hk hr hl (by omega) hn
  refine score_gain hk hs hz hu ?_ hf
  let t := n-2*r+3*(r+e.toNat)/2-s
  have ht : 1 ≤ t := by unfold t; omega
  have hx := rectangle he hl (by omega) (by omega)
    (show n-2*r+3*(r+e.toNat)/2=s+t by unfold t; omega) (by omega) ht hu
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) from Nat.cast_pos.mpr ht)
  linarith only [hx,mul_nonneg (show 0 ≤ (s:ℝ)+1 by positivity)
    (mul_nonneg (fixed_nn m n (r-1) (s-1)) (fixed_nn m n (r+1) (s+1)))]

open RowNewton in
theorem three_gain {e : Bool} (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r-1+s ≤ n)
    (hu : 0 < value m n r s) :
    target m.z < ((k:ℝ)+1)*(1-
      value m n (r-1) (s-1)*value m n (r+1) (s+1)/value m n r s^2) := by
  exact score_gain hk hs hz hu (RowNewton.diagonal (by omega) (by omega) hl hn hu)
    (fixed_error hz he hk hr hl)

end Third

end Patterns.Weighted.AxisFlow
