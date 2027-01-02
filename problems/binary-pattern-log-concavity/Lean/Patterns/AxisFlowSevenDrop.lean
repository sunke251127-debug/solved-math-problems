import Patterns.AxisFlowSevenShare

/-!
# A bound on one step of the seven-term share

The shorter time range gives an adjacent ratio at most 51/100.
A quadratic estimate controls the cost of one more time step
after summing the six weights in the ramp.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem shape (hx : 0 ≤ x) (hu : x ≤ 51/100) :
    224*(1-x)*x^5 ≤ windowGeometric 6 x := by
  simp only [windowGeometric,sum_range_succ,sum_range_zero]
  push_cast
  have hh : 224*(1-x)*x ≤ 54+6*x := by
    linarith only [sq_nonneg (224*x-109)]
  have hn (i : ℕ) := mul_le_mul_of_nonneg_right hu (pow_nonneg hx i)
  linarith only [hu,hn 1,hn 2,hn 3,mul_le_mul_of_nonneg_right hh (pow_nonneg hx 4),
    pow_nonneg hx 4]

theorem weight (hs : 1 ≤ s) (hq : q ≤ s) (ht : t ≤ s+q) :
    224*(q:ℝ)*(1-boxRatio 7 s q t)*boxRatio 7 s q t^5 ≤
      (s:ℝ)*windowGeometric 6 (boxRatio 7 s q t) := by
  let x := boxRatio 7 s q t
  have hx : 0 ≤ x := box_ratio_nonneg (by decide) _ _ _
  have hu : x ≤ 51/100 := short_ratio hs hq ht
  have hv : (q:ℝ) ≤ s := by exact_mod_cast hq
  change 224*(q:ℝ)*(1-x)*x^5 ≤ (s:ℝ)*windowGeometric 6 x
  linarith only [mul_le_mul_of_nonneg_left (shape hx hu) (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ (1-x)*x^5 from
      mul_nonneg (by linarith only [hu]) (pow_nonneg hx _))]

theorem ramp (hs : 1 ≤ s) (hq : q ≤ s) (ht : t ≤ s+q) (hb : 6+b=t+1) :
    224*(q:ℝ)*(1-boxRatio 7 s q t)*boxes 7 s q b ≤
      (s:ℝ)*windowRamp 6 (boxes 7 s q) t := by
  have hp : 1 ≤ 7 := by decide
  have hr : 0 < boxRatio 7 s q t := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ t)
    rw [hv,add_comm 1 v]
    exact (power_base hp q).ratio_next_pos _ _
  have he := window_geometric hp s q (by omega : b+5=t)
  apply le_of_mul_le_mul_right _ (pow_pos hr 5)
  linarith only [mul_le_mul_of_nonneg_right (weight hs hq ht) (boxes_nn 7 s q b),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s)]

theorem drop_bound (hs : 1 ≤ s) (hq : q ≤ s) (ht : t ≤ s+q) :
    16*(q:ℝ)*(windowShare 7 (s+1) q t-windowShare 7 (s+1) q (t+1)) ≤ 3 := by
  have hp : 1 ≤ 7 := by decide
  by_cases hl : 6 ≤ t+1
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hl
    have he := window_peel_bound (by decide : 2 ≤ 7) hs q
      (show 7-1+b=t+1 by omega)
    norm_num at he
    apply le_of_mul_le_mul_right _ (boxes_pos hp (s+1) (q+1) t)
    apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (by omega : 0 < s))
    have hh := mul_le_mul_of_nonneg_right (window_share_le 7 (s+1) q t)
      (boxes_nn 7 (s+1) (q+1) t)
    rw [window_ramp_mass hp] at hh
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q),
      ramp hs hq ht hb.symm,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s)]
  simp [windowShare,hitLag,show ¬ 6 ≤ t by omega,hl]

end Seven

end Patterns.Weighted.AxisFlow
