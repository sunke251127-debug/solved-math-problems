import Patterns.AxisFlowGrowthPower
import Patterns.AxisPressureLoss

/-!
# A power bound beyond eighty times the root

Use two copies of the same half power. One supplies
a numerical constant, the other absorbs the arbitrarily
large score. No real exponential estimate is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Switch AxisPressure

variable {P K p r s j n i : ℕ} {u v x y a b z : ℝ}

theorem half_linear (ha : 0 < a) (n : ℕ) : (n:ℝ)/a ≤ (1+1/a)^n := by
  cases n with
  | zero => simp
  | succ n =>
    have hh := tangent_product (by norm_num : (0:ℝ) ≤ 1) (show 0 ≤ 1+1/a by positivity) n
    rw [one_pow,one_mul,mul_one] at hh
    rw [Nat.cast_succ,show ((n:ℝ)+1)/a=(n+1)*(1/a) by ring]
    linarith only [hh]

theorem half_power (ha : 0 < a) (hn : 64 ≤ n) (ht : 80*a ≤ n) :
    (10:ℝ)^22 ≤ (1+1/a)^n := by
  have hn' : 0 < n := by omega
  have hh := growth_power (by norm_num : (0:ℝ) ≤ 80) (by decide : 1 ≤ 64) hn
  have hv : (80:ℝ)/n ≤ 1/a := by
    rw [div_le_div_iff₀ (by positivity) ha,one_mul]
    exact ht
  apply le_trans _ (hh.trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hv) _))
  norm_num

theorem double_power (ha : 0 < a) (hu : a ≤ 10^14) (hn : 64 ≤ n) (ht : 80*a ≤ n) :
    (2:ℝ)*n*ratioRoot a^(n*2) ≤ 1/1000 := by
  have h := mul_le_mul (half_power ha hn ht) (half_linear ha n) (by positivity) (by positivity)
  rw [← sq,← pow_mul] at h
  have hg : 1+1/a=(ratioRoot a)⁻¹ := by unfold ratioRoot; rw [inv_div]; field_simp
  rw [hg,inv_pow,← one_div] at h
  have ha' := (ratio_range ha).1
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ ha,
    one_mul] at h
  have hn' := show 0 ≤ (n:ℝ)*ratioRoot a^(n*2) by positivity
  linarith only [h,hu,hn']

theorem distant_loss (ha : 1 ≤ a) (hu : a ≤ 10^14) (hj : 278 ≤ j) (ho : j%2=1)
    (ht : 80*(2*a+1) ≤ (j:ℝ)+1) :
    ((j:ℝ)+1)*loss j (a*(a+1)) ≤ 1/50 := by
  have ha' : 0 < a := by linarith
  have he : j+1=(j/2+1)*2 := by omega
  have hn : (j:ℝ)+1=((j/2+1:ℕ):ℝ)*2 := by exact_mod_cast he
  have hh := double_power ha' hu (by omega : 64 ≤ j/2+1) (by linarith only [ht,hn])
  rw [← he,mul_comm (2:ℝ),← hn] at hh
  have hv := (ratio_range ha').1
  have hl : ratioRoot a^(j+1) ≤ 1/2 := by
    linarith only [hh,show 0 ≤ (j:ℝ)*ratioRoot a^(j+1) by positivity]
  have hc : 1/(a*(a+1)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hs := trial_loss_le (b:=20) ha' ho hl (by norm_num) (by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (j:ℝ)+1)]

end Patterns.Weighted.AxisFlow
