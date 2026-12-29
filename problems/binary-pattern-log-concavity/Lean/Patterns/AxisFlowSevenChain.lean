import Patterns.AxisFlowSevenMargin

/-!
# Propagating the weights through the six terms

Maintain both a lower bound on the last coefficient and a
lower bound on the weighted sum. Each step introduces just
one new denominator.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

theorem extend (ha : A*X ≤ B*Y) (hb : C*X ≤ B*V) (hh : R*Y ≤ L*U)
    (hr : 0 ≤ R) (hl : 0 ≤ L) (hc : 0 ≤ B) (he : 0 ≤ E) :
    A*R*X ≤ B*L*U ∧ (C*L+E*(A*R))*X ≤ B*L*(V+E*U) := by
  have hf : A*R*X ≤ B*L*U := by
    linarith only [mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_left hh hc]
  exact ⟨hf,by linarith only [mul_le_mul_of_nonneg_left hf he,mul_le_mul_of_nonneg_left hb hl]⟩

theorem chain {a b c₀ d e f₀ : ℝ} (ht : 0 ≤ x) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hd : 0 ≤ D) (h₁ : C*a ≤ D*(x+1)*b) (h₂ : (C+E)*b ≤ D*(x+2)*c₀)
    (h₃ : (C+2*E)*c₀ ≤ D*(x+3)*d) (h₄ : (C+3*E)*d ≤ D*(x+4)*e)
    (h₅ : (C+4*E)*e ≤ D*(x+5)*f₀) :
    sixNum x C E D*a ≤ sixDen x D*(6*a+5*b+4*c₀+3*d+2*e+f₀) := by
  have h₀ : (6*(D*(x+1))+5*C)*a ≤ D*(x+1)*(6*a+5*b) := by linarith only [h₁]
  have h' := extend h₁ h₀ h₂ (by positivity) (by positivity) (by positivity) (by norm_num : (0:ℝ) ≤ 4)
  have h'' := extend h'.1 h'.2 h₃ (by positivity) (by positivity) (by positivity)
    (by norm_num : (0:ℝ) ≤ 3)
  have h''' := extend h''.1 h''.2 h₄ (by positivity) (by positivity) (by positivity)
    (by norm_num : (0:ℝ) ≤ 2)
  have h := extend h'''.1 h'''.2 h₅ (by positivity) (by positivity) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1)
  simpa only [one_mul,sixNum,sixDen] using h.2

end Seven

end Patterns.Weighted.AxisFlow
