import Patterns.AxisFlowSecondSignal

/-!
# Retaining the attenuation of the companion root

A score with r slots has at least r free factors.
Pay for the mode with one and keep r minus one
full copies of the centered root.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v y R L E : ℝ}
  {X Y U V A B D J H M S Z : ℂ}

theorem second_trade (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 0 ≤ y) (hy : y ≤ R)
    (hq : 0 ≤ q) (hz : q ≤ 1) (hm : w*y ≤ q*R)
    (hl : 1 ≤ r) (hs : r ≤ s+1) (hi : i+1 ≤ r) :
    w^s*y^r ≤ R^r*q^i := by
  have hr := ha.trans hy
  obtain ⟨r,rfl⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
  have hv := pow_le_pow_of_le_one hw hu (show r ≤ s by omega)
  have hh := pow_le_pow_left₀ (mul_nonneg hw ha) hm r
  rw [mul_pow,mul_pow] at hh
  calc
    _ ≤ w^r*y^(r+1) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = w^r*y^r*y := by ring
    _ ≤ q^r*R^r*R := mul_le_mul hh hy ha (by positivity)
    _ = R^(r+1)*q^r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hz (by omega)) (by positivity)

theorem second_trade_amp (hw : 0 ≤ w) (hu : w ≤ 1) (ha : 0 ≤ y) (hy : y ≤ R)
    (hq : 0 ≤ q) (hz : q ≤ 1) (hm : w*y ≤ q*R)
    (hl : 1 ≤ r) (hs : r ≤ s+1) (hi : i+1 ≤ r)
    (ht : w*u ≤ L*(R+b)) (hL : 0 ≤ L) (hR : 0 < R) :
    w^(s+1)*y^r*u ≤ L*R*waveCeiling R b r*q^i := by
  have he := second_trade hw hu ha hy hq hz hm hl hs hi
  rw [pow_succ,show w^s*w*y^r*u = w^s*y^r*(w*u) by ring]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ w^s*y^r)).trans
  apply (mul_le_mul_of_nonneg_right he (show 0 ≤ L*(R+b) by positivity)).trans_eq
  unfold waveCeiling
  field_simp <;> ring

end Patterns.Weighted.AxisFlow
