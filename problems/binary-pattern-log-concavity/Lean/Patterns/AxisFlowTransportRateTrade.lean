import Patterns.AxisFlowTransportNineShort

/-!
# A lower bound for a ratio using two moment estimates

The gate in the denominator costs at most one free part.
Use the moment trade twice in the numerator. U measures the
smaller of the retained factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_trade (hp : 2 ≤ p) (hu : 1 ≤ u) (ha : 0 ≤ A)
    (hh : 9*(u:ℝ) ≤ 8*A*((p:ℝ)-1)*((s:ℝ)+1)) (hl : 0 < U)
    (he : U ≤ (s:ℝ)+1+15/16*u-A*((v:ℝ)+1)) :
    U*(U+1) ≤ ((v:ℝ)+1)*(v+2)*scoreRate p s u v := by
  have hp' : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))
  have h₁ := bounded_trade hp (by omega : 1 ≤ s+1) hu (A:=A)
    (by push_cast; exact hh) (v+1)
  have h₂ := bounded_trade hp (by omega : 1 ≤ s+1+1) hu (A:=A)
    (by
      push_cast
      linarith only [hh,show 0 ≤ 8*A*((p:ℝ)-1) by positivity]) v
  rw [show s+1-1=s by omega,show v+1+1=v+2 by omega] at h₁
  rw [show s+1+1-1=s+1 by omega] at h₂
  push_cast at h₁ h₂
  have h₃ : U*boxes p (s+1) u (v+1) ≤ ((v:ℝ)+2)*boxes p s u (v+2) := by
    rw [show (v:ℝ)+2=v+1+1 by ring]
    exact (mul_le_mul_of_nonneg_right he (boxes_nn _ _ _ _)).trans h₁
  have h₄ : (U+1)*boxes p (s+1) (u+1) v ≤ ((v:ℝ)+1)*boxes p (s+1) u (v+1) := by
    apply le_trans _ h₂
    exact mul_le_mul (by linarith only [he,ha]) (boxes_gate_le p (s+1) u v)
      (boxes_nn _ _ _ _) (by linarith only [he,ha,hl])
  rw [scoreRate,← mul_div_assoc,le_div_iff₀ (boxes_pos (by omega : 1 ≤ p) _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left h₄ hl.le,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (v:ℝ)+1 by positivity)]

end Patterns.Weighted.AxisFlow
