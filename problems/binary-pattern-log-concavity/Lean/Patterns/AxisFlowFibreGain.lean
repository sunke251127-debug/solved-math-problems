import Patterns.AxisFlowFibreError

/-!
# Turning the relative error into a score gap

The Newton factor contributes a positive constant to the
gap. Only the part s/(s+1) of the relative error is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem score_gain {H' : ℝ} (hk : 4 ≤ k) (hs : s ≤ k+1) (hz : 0 ≤ z)
    (hb : 0 < B) (hc : ((s:ℝ)+1)*A ≤ (s:ℝ)*H')
    (hf : -z*B^2 ≤ 3*((k:ℝ)+1)*(B^2-H')) :
    (2-z)/3 < ((k:ℝ)+1)*(1-A/B^2) := by
  have hl : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (s:ℝ) ≤ k+1 := by exact_mod_cast hs
  have hm : 0 < 3*((k:ℝ)+1)-2*(s+1)+z := by linarith
  rw [show 1-A/B^2 = (B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],← mul_div_assoc,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (s:ℝ)+1 by positivity)
  linarith only [mul_pos hm (sq_pos_of_pos hb),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*((k:ℝ)+1) by positivity),
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) s)]

theorem gain {e : Bool} (hz : 1 ≤ m.z) (he : m.boundary=(e.toNat:ℝ))
    (hk : 4 ≤ k) (hr : k ≤ r) (hl : r ≤ s+1) (hs : s ≤ k+1) (hn : r+s+1 ≤ n)
    (hu : 0 < fixed m n r s) :
    (2-m.z)/3 < ((k:ℝ)+1)*(1-
      fixed m n (r-1) (s-1)*fixed m n (r+1) (s+1)/fixed m n r s^2) := by
  have hf := fixed_error hz he hk hr hl (by omega) hn
  refine score_gain hk hs m.hz hu ?_ hf
  let t := n-2*r+3*(r+e.toNat)/2-s
  have ht : 1 ≤ t := by unfold t; omega
  have hx := rectangle he hl (by omega) (by omega)
    (show n-2*r+3*(r+e.toNat)/2=s+t by unfold t; omega) (by omega) ht hu
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ) from Nat.cast_pos.mpr ht)
  linarith only [hx,mul_nonneg (show 0 ≤ (s:ℝ)+1 by positivity)
    (mul_nonneg (fixed_nn m n (r-1) (s-1)) (fixed_nn m n (r+1) (s+1)))]

end Fibre

end Patterns.Weighted.AxisFlow
