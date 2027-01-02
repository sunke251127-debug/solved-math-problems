import Patterns.AxisFlowUlcOneCount

/-!
# Concavity of the remaining boundary multiplier

Both summands have a nonpositive second difference. For the free
fraction the common denominator can vanish only when the first
evaluation is at zero and there are no free indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem one_frac_concave (s t : ℕ) :
    oneFrac s t + oneFrac s (t+2) ≤ 2*oneFrac s (t+1) := by
  by_cases h : s+t=0
  · have h1 : s=0 := by omega
    have h2 : t=0 := by omega
    subst s t
    norm_num [oneFrac]
  have h0 : 0 < (s:ℝ)+t := by exact_mod_cast (show 0 < s+t by omega)
  unfold oneFrac
  push_cast
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) s]

theorem mark_concave (hq : 2 ≤ q) (hm : q+1 ≤ n) :
    markRate (q+2) (n+1)+markRate (q-2) (n-1) ≤ 2*markRate q n := by
  obtain ⟨_,hl,hr⟩ := mark_extra hq hm
  linarith only [hl,hr]

theorem one_pay_nn (b s q n t : ℕ) : 0 ≤ onePay b s q n t := by
  unfold onePay oneFrac markRate
  split <;> positivity

theorem one_pay_adj (hq : 2 ≤ q) (hm : q+1 ≤ n) (b s t : ℕ) :
    onePay b s (q+2) (n+1) t * onePay b s (q-2) (n-1) (t+2) ≤
      onePay b s q n (t+1)^2 := by
  have hh : onePay b s (q+2) (n+1) t + onePay b s (q-2) (n-1) (t+2) ≤
      2*onePay b s q n (t+1) := by
    by_cases hb : b=0
    · norm_num [onePay,hb]
    simp only [onePay,if_neg hb]
    linarith only [mark_concave hq hm,one_frac_concave s t]
  have he := pow_le_pow_left₀ (add_nonneg (one_pay_nn _ _ _ _ _) (one_pay_nn _ _ _ _ _)) hh 2
  linarith only [he,sq_nonneg (onePay b s (q+2) (n+1) t-onePay b s (q-2) (n-1) (t+2))]

end Patterns.Weighted.AxisFlow
