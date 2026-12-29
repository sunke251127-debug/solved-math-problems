import Patterns.AxisFlowTransportFourRows

/-!
# A sufficient bound for the forward test

The two slot factors are bounded by the product of the score scale
and the preceding multiplicity. The remaining estimate has no slot penalty.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem forward_by_length (hp : 1 ≤ p) (ha : 0 ≤ A)
    (hk : q+1 ≤ k) (hm : q+1 ≤ m)
    (hh : 16*boxScale p k^2 ≤ ((t:ℝ)+1)^2*(A*prevRate p s q t+B)) :
    ScoreBudget p k s q m t A B (forwardCost p t) := by
  have he : ((k:ℝ)+1)^2*forwardCost p t ≤ A*prevRate p s q t+B := by
    rw [forwardCost,← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold boxScale at hh
    linarith only [hh]
  have hl : (q:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast (show q+1 ≤ k+1 by omega)
  have hr : (q:ℝ)+2 ≤ (m:ℝ)+1 := by exact_mod_cast (show q+2 ≤ m+1 by omega)
  have hx := mul_le_mul hl hr (by positivity) (by positivity)
  unfold ScoreBudget
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ ((q:ℝ)+1)*(q+2) by positivity),
    mul_le_mul_of_nonneg_right hx (mul_nonneg ha (prev_rate_pos hp s q t).le)]

theorem box_scale_mono (hs : k ≤ s) (p : ℕ) : boxScale p k^2 ≤ boxScale p s^2 := by
  unfold boxScale
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hs) 2

theorem four_forward (hp : 15 ≤ p) (hs : k ≤ s) (hk : 16 ≤ k) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (he : 200 ≤ A*((p:ℝ)-1)^2) :
    ForwardCertificate p k s A B := by
  intro q m t _ hq hm
  apply forward_by_length (by omega : 1 ≤ p) ha hq hm
  have hl := mul_le_mul_of_nonneg_left (four_floor hp (hk.trans hs) q t) ha
  linarith only [hl,mul_le_mul_of_nonneg_right he (sq_nonneg (boxScale p s)),
    box_scale_mono hs p,mul_nonneg (sq_nonneg ((t:ℝ)+1)) hb]

end Patterns.Weighted.AxisFlow
