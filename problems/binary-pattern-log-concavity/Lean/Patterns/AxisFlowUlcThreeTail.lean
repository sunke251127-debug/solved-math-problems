import Patterns.AxisFlowUlcThreeCross

/-!
# Reduction to the first two lengths only

Past the first two lengths the free binomial ratio is large enough.
At the two shorter lengths the first translated row is still uncapped,
so one direct inequality on its adjacent entries suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem three_ratio (ht : 2 ≤ t) : threePile t ≤ 3*prior threePile t := by
  cases t with
  | zero => omega
  | succ t =>
    have hh : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have he := boxes_free (p:=1) 3 t
    push_cast at he
    rw [prior]
    unfold threePile
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+1 by positivity)
    linarith only [he,boxes_nn 1 3 0 t,mul_le_mul_of_nonneg_right hh (boxes_nn 1 3 0 t)]

theorem three_long (ht : 2 ≤ t) (d : ℕ) :
    (hitSquare d ⊛ hitSquare d ⊛ threePile) (d+(d+t)) * threePile t ≤
      2*(hitSquare d ⊛ threePile) (d+t)^2 := by
  have he := three_mixed d t
  rw [three_at] at he ⊢
  have hh := mul_le_mul_of_nonneg_right (wedge_ramp_mono d (d+t)) (three_base.nn t)
  have hl := mul_le_mul_of_nonneg_left (three_ratio ht) (wedge_ramp_nn d (d+t))
  have hn : 0 ≤ ((d:ℝ)+2)^2 := by positivity
  linarith only [he,mul_le_mul_of_nonneg_left hh hn,mul_le_mul_of_nonneg_left hl hn,
    sq_nonneg (((d:ℝ)+2)^2*prior threePile t-(hitWedge d ⊛ hitRamp) (d+t))]

theorem three_early (hh : 2*((d:ℝ)+2)^2*prior (hitSquare d ⊛ threePile) (d+t)*threePile t ≤
      (hitSquare d ⊛ threePile) (d+t)^2) :
    (hitSquare d ⊛ hitSquare d ⊛ threePile) (d+(d+t)) * threePile t ≤
      2*(hitSquare d ⊛ threePile) (d+t)^2 := by
  rw [three_prior] at hh
  have ha := three_base.nn t
  have hb := prior_nn three_base.nn t
  have hc := prior_nn (prior_nn three_base.nn) t
  have hd := wedge_ramp_nn d (d+t)
  linarith only [hh,three_mixed d t,
    show 0 ≤ ((d:ℝ)+2)^4*prior (prior threePile) t*threePile t by positivity,
    show 0 ≤ ((d:ℝ)+2)^2*(hitWedge d ⊛ hitRamp) (d+t)*prior threePile t by positivity]

end Patterns.Weighted.AxisFlow
