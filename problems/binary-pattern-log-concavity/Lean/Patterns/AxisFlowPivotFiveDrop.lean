import Patterns.AxisFlowPivotFiveWeight

/-!
# Controlling one increment of residual length

Before the midpoint, the cost of moving the upper endpoint by
one is at most one tenth after weighting by the number of bounded
parts. The estimate also covers the first three coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace FiveMoment

theorem early_ramp (hs : 1 ≤ s) (ht : 2*t ≤ s) (hb : 4+b=t+1) (q : ℕ) :
    200*(q:ℝ)*(1-boxRatio 5 s q t)*boxes 5 s q b ≤
      (s:ℝ)*windowRamp 4 (boxes 5 s q) t := by
  have hp : 1 ≤ 5 := by decide
  have hr : 0 < boxRatio 5 s q t := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
    rw [hv,add_comm 1 v]
    exact (power_base hp q).ratio_next_pos _ _
  have he := window_geometric hp s q (by omega : b+3=t)
  apply le_of_mul_le_mul_right _ (pow_pos hr 3)
  linarith only [mul_le_mul_of_nonneg_right (early_weight hs ht q) (boxes_nn 5 s q b),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s)]

theorem early_drop (hs : 1 ≤ s) (ht : 2*t ≤ s) (q : ℕ) :
    10*(q:ℝ)*(windowShare 5 (s+1) q t-windowShare 5 (s+1) q (t+1)) ≤ 1 := by
  have hp : 1 ≤ 5 := by decide
  by_cases hl : 4 ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hl
    have he := window_peel_bound (by decide : 2 ≤ 5) hs q
      (show 5-1+b=t+1 by omega)
    norm_num at he
    apply le_of_mul_le_mul_right _ (boxes_pos hp (s+1) (q+1) t)
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (by omega : 0 < s))
    have hh := mul_le_mul_of_nonneg_right (window_share_le 5 (s+1) q t)
      (boxes_nn 5 (s+1) (q+1) t)
    rw [window_ramp_mass hp] at hh
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
      early_ramp hs ht hb.symm q,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s)]
  simp [windowShare,hitLag,show ¬ 4 ≤ t by omega,hl]

end FiveMoment

end Patterns.Weighted.AxisFlow
