import Patterns.AxisFlowEdgeGap

/-!
# An explicit price for the dimer error at the support

The free parameter w is the deficit in the auxiliary
binomial ratio x = 1 - w/k. Use any j for which
j + 1 is at most the displacement p - 2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {P K p n k j d i a l : ℕ} {c : Center} {x y z w u v b e t : ℝ}

theorem edge_charge (hk : 2 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (hu : w ≤ y)
    (hi : j+1 ≤ p-2) (ha : 32*((d:ℝ)+2)*(1+z)*w^(j+1) ≤ y^j) :
    16*((d:ℝ)+2)*((y+2)*(1+z)*(w/y)^(p-2)) ≤ 1 := by
  have hy : 0 < y := by linarith only [hk]
  have hm := pow_le_pow_of_le_one (div_nonneg hw hy.le) ((div_le_one hy).mpr hu) hi
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_right (show y+2 ≤ 2*y by linarith only [hk])
      (show 0 ≤ 1+z by positivity)) hm (by positivity) (by positivity))
    (show 0 ≤ 16*((d:ℝ)+2) by positivity)).trans
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,pow_succ y]
  convert mul_le_mul_of_nonneg_right ha hy.le using 1 <;> ring

theorem edge_offset (hd : 3 ≤ d) (hw : (d:ℝ)+2 ≤ 2*w) (hu : 2*w ≤ k)
    (hn : n ≤ 2*k+d) :
    1/2 ≤ 1-w/(k:ℝ) ∧ 1-w/(k:ℝ) ≤ 1 ∧
    (n:ℝ)*(1-w/(k:ℝ)) ≤ 2*(k:ℝ)-2 := by
  have he : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hw' : 0 < w := by linarith only [hw,he]
  have hk : 0 < (k:ℝ) := by linarith only [hu,hw']
  have hh : w/(k:ℝ) ≤ 1/2 := (div_le_iff₀ hk).mpr (by linarith only [hu])
  have hx : 0 ≤ 1-w/(k:ℝ) := by linarith only [hh]
  refine ⟨by linarith only [hh],sub_le_self _ (by positivity),?_⟩
  have hl : (n:ℝ) ≤ 2*k+d := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right hl hx).trans
  have ht : w/(k:ℝ)*k = w := div_mul_cancel₀ _ hk.ne'
  linarith only [ht,hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (show 0 ≤ w/(k:ℝ) by positivity)]

end Patterns.Weighted.AxisFlow
