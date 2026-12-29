import Patterns.AxisFlowTransportDirectSquare

/-!
# Two alternatives for the forward coefficient

The first test uses the variation of the score rate. The second
bounds the whole mixed product. It keeps both length factors and
works at length zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def rateHead (p s q t : ℕ) : ℝ :=
  ((s:ℝ)+q-1)*(s+q)*(1+t/((p:ℝ)*(s+1)))

def DirectCost (p s q t d : ℕ) (x : ℝ) : Prop :=
  16*(((p:ℝ)-2)*d-1)^2 ≤ (d:ℝ)^2*x*((t:ℝ)+1)^2 ∨
  rateHead p s q t*((t:ℝ)+((p:ℝ)-2)*d)*((t:ℝ)+((p:ℝ)-2)*d+1) ≤
    ((d:ℝ)^2*x+1)*((s:ℝ)+1)*(s+2)*(t+1)*(t+2)

theorem rate_head_bound (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*scoreRate p (s-1) (q-1) t ≤ rateHead p s q t := by
  rw [scoreRate,← mul_div_assoc,div_le_iff₀ (boxes_pos hp _ _ _)]
  apply le_trans (left_component hp (s-1) (q-1) t)
  apply mul_le_mul_of_nonneg_right _ (boxes_nn _ _ _ _)
  rw [Nat.cast_sub hs,Nat.cast_sub hq,Nat.cast_one,rateHead,
    show (s:ℝ)-1+((q:ℝ)-1)+1=s+q-1 by ring,
    show (s:ℝ)-1+((q:ℝ)-1)+2=s+q by ring,
    show (s:ℝ)-1+2=s+1 by ring]

theorem direct_rate_compare (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q) (u : ℕ)
    (hv : (v:ℝ)+1 ≤ X)
    (hh : rateHead p s q t*X*(X+1) ≤ y*((s:ℝ)+1)*(s+2)*(t+1)*(t+2)) :
    scoreRate p (s-1) (q-1) t ≤ y*scoreRate p s u v := by
  have hp' := score_rate_pos hp (s-1) (q-1) t
  have hH := rate_head_bound hp hs hq t
  have hH' : 0 < rateHead p s q t := lt_of_lt_of_le (by positivity) hH
  have hx : 0 < X := by linarith
  have hy : 0 ≤ y := by
    by_contra! he
    have hl := mul_neg_of_neg_of_pos he (show 0 < ((s:ℝ)+1)*(s+2)*(t+1)*(t+2) by positivity)
    linarith only [hl,hh,show 0 ≤ rateHead p s q t*X*(X+1) by positivity]
  have hu := mul_le_mul hv (show (v:ℝ)+2 ≤ X+1 by linarith) (by positivity) hx.le
  have hr := (score_rate_floor hp s u v).trans
    (mul_le_mul_of_nonneg_right hu (score_rate_pos hp s u v).le)
  apply le_of_mul_le_mul_left _ (show 0 < ((t:ℝ)+1)*(t+2)*X*(X+1) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hH (show 0 ≤ X*(X+1) by positivity),
    mul_le_mul_of_nonneg_right hh (score_rate_pos hp s u v).le,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ y*((t:ℝ)+1)*(t+2) by positivity)]

end Patterns.Weighted.AxisFlow
