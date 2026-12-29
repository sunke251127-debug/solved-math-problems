import Patterns.AxisFlowTransportNineSlots

/-!
# Two factors in the forward estimate

Separate the factor from the free-part count and the length
factor. This permits different cutoffs at small widths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem trade_head (hp : 1 ≤ p) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (ht : (t:ℝ) ≤ A*((p:ℝ)*(s+1))) :
    rateHead p s q t ≤ ((s:ℝ)+q-1)*(s+q)*(1+A) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx : 0 < (s:ℝ)+q-1 := by
    linarith only [show (1:ℝ) ≤ s by exact_mod_cast hs,show (1:ℝ) ≤ q by exact_mod_cast hq]
  rw [rateHead]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (t:ℝ)/((p:ℝ)*(s+1)) ≤ A := (div_le_iff₀ (by positivity)).mpr ht
  linarith only [he]

theorem nine_head (hs : 1 ≤ s) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hw : q+2*d ≤ s+1) (ht : t ≤ 9*d+2) :
    rateHead 9 s q t*((t:ℝ)+7*d)*((t:ℝ)+7*d+1) ≤
      513*((s:ℝ)+q-1)*(s+q)*(d:ℝ)^2 := by
  have hx : (t:ℝ) ≤ 1/2*((9:ℕ):ℝ)*((s:ℝ)+1) := by
    push_cast
    linarith only [show 2*(t:ℝ) ≤ 9*((s:ℝ)+1) by exact_mod_cast (by omega : 2*t ≤ 9*(s+1))]
  rw [mul_assoc] at hx
  have he := trade_head (by decide : 1 ≤ 9) hs hq hx
  have h₁ : (t:ℝ)+7*d ≤ 18*(d:ℝ) := by exact_mod_cast (by omega : t+7*d ≤ 18*d)
  have h₂ : (t:ℝ)+7*d+1 ≤ 19*(d:ℝ) := by exact_mod_cast (by omega : t+7*d+1 ≤ 19*d)
  have hh : 0 < (s:ℝ)+q-1 := by
    linarith only [show (1:ℝ) ≤ s by exact_mod_cast hs,show (1:ℝ) ≤ q by exact_mod_cast hq]
  exact (mul_le_mul (mul_le_mul he h₁ (by positivity) (by positivity))
    h₂ (by positivity) (by positivity)).trans (le_of_eq (by ring))

end Patterns.Weighted.AxisFlow
