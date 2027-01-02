import Patterns.AxisFlowDelayFour

/-!
# A geometric bound at the end of a seven-term window

A bound on the last adjacent coefficient ratio controls all seven
terms in the convolution. This lets the window share feed back
into a sharper bound on the next ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem share_of_ratio (hx : 0 < x) (hy : y ≤ 1)
    (hh : 7 ≤ (1-y)*(∑ i ∈ range 7, (x⁻¹)^(6-i)))
    (hr : boxRatio 7 s q t ≤ x) : y ≤ windowShare 7 s q t := by
  have hp : 1 ≤ 7 := by decide
  by_cases ht : 6 ≤ t
  · have he : (∑ i ∈ range 7, (x⁻¹)^(6-i))*boxes 7 s q (t-6) ≤
        boxes 7 s (q+1) t := by
      rw [sum_mul,boxes,gate_eval]
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [if_pos (by omega : i ≤ t),inv_pow,inv_mul_le_iff₀ (pow_pos hx _)]
      have h := box_ratio_power hp s q (by omega : t-6+(6-i) ≤ t)
      rw [show t-6+(6-i)=t-i by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (box_ratio_nonneg hp _ _ _) hr _) (boxes_nn _ _ _ _))
    have hm := window_share_mul hp s q t
    norm_num [hitLag,ht] at hm
    apply le_of_mul_le_mul_right _ (boxes_pos hp s (q+1) t)
    linarith only [hm,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_right hh (boxes_nn 7 s q (t-6))]
  simpa [windowShare,hitLag,ht] using hy

theorem ratio_of_share (hs : 1 ≤ s) (hx : 0 ≤ x)
    (ht : (1-x)*t ≤ x*((s:ℝ)+q*y)) (hh : y ≤ windowShare 7 s (q-1) (t-1)) :
    boxRatio 7 s q t ≤ x := by
  have hp : 1 ≤ 7 := by decide
  have hl : (s:ℝ)+q*y ≤ windowLevel 7 s q (t-1) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have he : (windowLevel 7 s q (t-1)+t)*boxRatio 7 s q t=t := by
    have hb : (1-boxRatio 7 s q t)*boxes 7 s q t = boxes 7 (s-1) q t := by
      simpa only [Nat.sub_add_cancel hs] using box_loss_mul hp (s-1) q t
    apply mul_right_cancel₀ (boxes_pos hp s q t).ne'
    linarith only [window_level_fraction hp hs q t,
      congrArg (fun u => (windowLevel 7 s q (t-1)+t)*u) hb]
  have hpos := window_level_pos hp hs q (t-1)
  apply le_of_mul_le_mul_left _ (show 0 < windowLevel 7 s q (t-1)+t by positivity)
  linarith only [ht,he,mul_le_mul_of_nonneg_left hl hx]

end Seven

end Patterns.Weighted.AxisFlow
