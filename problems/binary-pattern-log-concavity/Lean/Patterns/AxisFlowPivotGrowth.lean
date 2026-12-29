import Patterns.AxisFlowPivotLevel

/-!
# A quantitative change in the ratio of successive scores

The two lengths differ by exactly two. The gain from these
two positions pays for the full factor (s+1)/s at every q ≤ s.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem level_fraction_compare (hs : 0 < X) (ht : 0 ≤ Y) (ha : 0 < A) (hb : 0 < B)
    (hu : A ≤ 2*X) (hr : (X+1)*A ≤ X*B) :
    (X+1)*A/(A+(Y+2)) ≤ X*B/(B+Y) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr ht,mul_le_mul_of_nonneg_right hu hb.le]

theorem score_fraction (hp : 1 ≤ p) (hs : 1 ≤ s) (q t : ℕ) :
    boxes p (s-1) q t / boxes p s q t =
      windowLevel p s q (t-1)/(windowLevel p s q (t-1)+t) := by
  have ha := window_level_pos hp hs q (t-1)
  rw [div_eq_div_iff (boxes_pos hp _ _ _).ne' (by positivity),mul_comm]
  exact window_level_fraction hp hs q t

theorem score_fraction_compare (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : q ≤ s) (t : ℕ) :
    ((s:ℝ)+1)*(boxes p (s-1) q (t+2) / boxes p s q (t+2)) ≤
      s*(boxes p s (q+1) t / boxes p (s+1) (q+1) t) := by
  have hs' : 1 ≤ s+1 := by omega
  have hu : windowLevel p s q (t+1) ≤ 2*(s:ℝ) := by
    linarith only [window_level_le p s q (t+1),show (q:ℝ) ≤ s by exact_mod_cast hq]
  have he := score_fraction hp hs' (q+1) t
  rw [Nat.add_sub_cancel] at he
  rw [score_fraction hp hs,he,show t+2-1=t+1 by omega,← mul_div_assoc,← mul_div_assoc]
  push_cast
  exact level_fraction_compare (by exact_mod_cast (show 0 < s by omega)) (Nat.cast_nonneg _)
    (window_level_pos hp hs _ _) (window_level_pos hp hs' _ _) hu (window_level_raise hp hs hq t)

end Patterns.Weighted.AxisFlow
