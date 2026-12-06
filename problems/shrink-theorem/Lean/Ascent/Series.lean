import Ascent.Asymptotic
import Ascent.Factorial
import Ascent.GrowthPeaks
import Ascent.PeakCriterion
import Mathlib.Analysis.SpecificLimits.Basic

namespace Ascent

open Real Filter
open scoped Topology

noncomputable def egfCoeff (n : Nat) : ℝ := (A n : ℝ) / n.factorial

theorem egfCoeff_pos (n : Nat) : 0 < egfCoeff n := by
  have ha : (0:ℝ) < A n := by exact_mod_cast A_pos n
  exact div_pos ha (by exact_mod_cast Nat.factorial_pos n)

theorem coefficient_peaks : HasLargePeaks egfCoeff :=
  Growth.egf_large_peaks A 35 33 A_pos A_le_factorial sharp_log_eventually

theorem ogf_root_tendsto :
    Tendsto (fun n : Nat => Growth.positiveRoot n (A n : ℝ)) atTop atTop := by
  have hratio := Growth.normalized_log_tendsto A 35 33 sharp_log_eventually
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := hratio.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  apply Real.tendsto_exp_atTop.comp
  apply tendsto_atTop.2
  intro K
  filter_upwards [hg,hL.eventually_ge_atTop (2*K),eventually_gt_atTop (1:ℕ)] with n hn hk he
  have hn' : (1:ℝ) < n := by exact_mod_cast he
  have hn0 : (0:ℝ) < n := by linarith
  have hlog := Real.log_pos hn'
  have hi := (lt_div_iff₀ (mul_pos hn0 hlog)).mp hn
  apply (le_div_iff₀ hn0).mpr
  change 2*K ≤ log (n:ℝ) at hk
  nlinarith only [hi,mul_le_mul_of_nonneg_left hk hn0.le]

/-- Absolute convergence at every radius (and thus at every complex argument of that modulus). -/
theorem egf_summable (r : ℝ) (hr : 0 ≤ r) : Summable (fun n : Nat => egfCoeff n * r^n) := by
  have hg := Growth.egf_root_tendsto_zero A 33 (Eventually.of_forall A_pos)
    (sharp_log_eventually.mono (fun _ h => h.2))
  have hmul : Tendsto (fun n : Nat => Growth.positiveRoot n (egfCoeff n) * r) atTop (𝓝 0) := by
    simpa [egfCoeff] using hg.mul_const r
  apply (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).of_norm_bounded_eventually_nat
  filter_upwards [hmul.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    eventually_gt_atTop (0:Nat)] with n hn hn'
  have h := pow_le_pow_left₀ (mul_nonneg (Growth.positiveRoot_pos _ _).le hr) hn.le n
  rw [mul_pow,Growth.positiveRoot_pow n hn' _ (egfCoeff_pos _)] at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (egfCoeff_pos n).le (pow_nonneg hr n))] using h

/-- The positive real axis alone rules out every finite-order upper bound. -/
theorem egf_infinite_order (R₀ C : ℝ) (D : Nat) (hC : 0 ≤ C) :
    ∃ r : ℝ, R₀ ≤ r ∧ 0 < r ∧ exp (C*r^D) < ∑' n : Nat, egfCoeff n * r^n := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let c := (C*2^D+1)/log 2
  have hc : 0 ≤ c := div_nonneg (by positivity) hlog.le
  obtain ⟨R,m,hR,hR1,hm,_,hpeak⟩ := coefficient_peaks R₀ c D 0 hc
  have hRpos : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hpeak0 := hpeak 0
  have h₀ : egfCoeff 0 = 1 := by norm_num [egfCoeff,A,words]
  simp only [h₀,pow_zero,mul_one] at hpeak0
  have hcm : (C*2^D+1)*(R:ℝ)^D ≤ (m:ℝ)*log 2 := by
    have := mul_le_mul_of_nonneg_right hm hlog.le
    dsimp [c] at this
    field_simp [hlog.ne'] at this
    simpa only [Nat.cast_zero,zero_mul,zero_add,mul_comm (log 2)] using this
  have hpospow : 0 < (R:ℝ)^D := pow_pos hRpos _
  have he : exp (C*(2*(R:ℝ))^D) < (2:ℝ)^m := by
    calc
      _ < exp ((m:ℝ)*log 2) := by
        apply Real.exp_lt_exp.mpr
        rw [mul_pow]
        nlinarith
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]
  have hterm : (2:ℝ)^m ≤ egfCoeff m * (2*(R:ℝ))^m := by
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hpeak0 (by positivity : 0 ≤ (2:ℝ)^m)]
  refine ⟨2*R,by linarith,by positivity, (he.trans_le hterm).trans_le ?_⟩
  exact (egf_summable (2*R) (by positivity)).le_tsum m
    (fun n _ => mul_nonneg (egfCoeff_pos n).le (by positivity))

end Ascent
