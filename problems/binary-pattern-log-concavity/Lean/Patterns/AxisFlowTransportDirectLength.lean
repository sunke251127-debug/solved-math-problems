import Patterns.AxisFlowTransportDirectAll

/-!
# A sufficient lower bound at one length

Only one previous-entry ratio remains. Its required multiplier
depends on q+1 instead of k+1.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem cost_by_length (hp : 5 ≤ p) (hd : 1 ≤ d) (s q t : ℕ) :
    DirectCost p s q t d (16*((p:ℝ)-2)^2/((t:ℝ)+1)^2) := by
  left
  have hh : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ ((p:ℝ)-2)*d := by nlinarith
  rw [mul_assoc _ (_ / _),div_mul_cancel₀ _ (by positivity)]
  linarith only [hl]

theorem budget_by_length (hp : 5 ≤ p) (ha : 0 ≤ A) (hi : 1 ≤ i)
    (he : 16*((p:ℝ)-2)^2*((k:ℝ)+1)*(q+1) ≤ ((t:ℝ)+1)^2*(A*prevRate p s q t)) :
    ScoreBudget p k s q (q+i) t A 0 (16*((p:ℝ)-2)^2/((t:ℝ)+1)^2) := by
  have hh : ((k:ℝ)+1)*(q+1)*(16*((p:ℝ)-2)^2/((t:ℝ)+1)^2) ≤ A*prevRate p s q t := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [he]
  have hm : (q:ℝ)+2 ≤ ((q+i:ℕ):ℝ)+1 := by exact_mod_cast (by omega : q+2 ≤ q+i+1)
  unfold ScoreBudget
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((q:ℝ)+2)*(k+1) by positivity),
    mul_le_mul_of_nonneg_right hm (mul_nonneg (show 0 ≤ A*((k:ℝ)+1) by positivity)
      (prev_rate_pos (by omega : 1 ≤ p) s q t).le)]

theorem direct_by_length (hp : 5 ≤ p) (ha : 0 ≤ A)
    (he : ∀ q t : ℕ, 1 ≤ q → q+1 ≤ k →
      16*((p:ℝ)-2)^2*((k:ℝ)+1)*(q+1) ≤ ((t:ℝ)+1)^2*(A*prevRate p s q t)) :
    DirectCertificate p k s A 0 := by
  intro q i t d hq hk _ hd hi
  exact ⟨_,cost_by_length hp hd s q t,budget_by_length hp ha (hd.trans hi)
    (he _ _ hq (by omega))⟩

end Patterns.Weighted.AxisFlow
