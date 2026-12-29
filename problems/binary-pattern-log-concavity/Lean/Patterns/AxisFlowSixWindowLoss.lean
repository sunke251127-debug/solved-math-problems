import Patterns.AxisFlowSixWindowLead

/-!
# The early loss in the coefficient level

Bound the last term of the gate by reciprocal powers and charge its loss to the time parameter.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

theorem loss_scalar (hx : 0 < x) (hu : x ≤ 103/200)
    (hq : 0 < Y) (ht : 0 ≤ X) (he : 189*Y*x ≤ 100*(1-x)*X) :
    (6:ℝ) ≤ (1-(1-X/(14*Y)))*(∑ i ∈ range 6, (x⁻¹)^(6-1-i)) := by
  have hp : 8400*(1-x)*x^4 ≤ 189*(1+x+x^2) := by
    have hh : 4*(1-x)*x ≤ 1 := by linarith only [sq_nonneg (2*x-1)]
    linarith only [hu,mul_le_mul_of_nonneg_right hu hx.le,
      mul_le_mul_of_nonneg_right hu (pow_nonneg hx.le 2),
      mul_le_mul_of_nonneg_right hh (pow_nonneg hx.le 3)]
  norm_num [sum_range_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hx.le 4),
    mul_le_mul_of_nonneg_right hp ht,
    mul_nonneg ht (pow_nonneg hx.le 3),mul_nonneg ht (pow_nonneg hx.le 4),
    mul_nonneg ht (pow_nonneg hx.le 5)]

theorem short_level (hq : 1 ≤ q) (hs : q+1 ≤ s) (ht : t+1 ≤ s+q) :
    (s:ℝ)+q-1/14*t ≤ windowLevel 6 s q t := by
  have hl : 1 ≤ s := by omega
  have hp : 1 ≤ 6 := by decide
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hh : 1-(t:ℝ)/(14*q) ≤ windowShare 6 s (q-1) t := by
    by_cases ht₀ : t = 0
    · subst t
      norm_num [windowShare,hitLag]
    let x := boxRatio 6 s (q-1) t
    have hx : 0 < x := by
      obtain ⟨v,hv⟩ : ∃ v, t=v+1 := ⟨t-1,by omega⟩
      unfold x
      rw [hv]
      exact (power_base hp (q-1)).ratio_next_pos _ _
    have hu : x ≤ 103/200 := short_ratio hl (by omega) (by omega)
    refine share_of_ratio hp hx (by exact sub_le_self _ (by positivity)) ?_ le_rfl
    apply loss_scalar hx hu hq' (Nat.cast_nonneg _)
    have ha : 189*(q:ℝ) ≤ 100*windowLevel 6 s (q-1) (t-1) := by
      have hb := short_share hl (by omega : q-1-1 ≤ s) (by omega : t-1 ≤ s+(q-1-1))
      have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (q-1))
      unfold windowLevel
      rw [Nat.cast_sub hq,Nat.cast_one] at hc ⊢
      linarith only [hc,show (q:ℝ)+1 ≤ s by exact_mod_cast hs]
    unfold x at *
    linarith only [mul_le_mul_of_nonneg_right ha hx.le,ratio_level hp hl (q-1) t]
  unfold windowLevel
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hq'.le))
  field_simp
  linarith

end SixWindow

end Patterns.Weighted.AxisFlow
