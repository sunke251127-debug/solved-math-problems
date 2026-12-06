import Ascent.Asymptotic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Ascent.AnalyticRadius

open Real Filter
open scoped Topology NNReal ENNReal

noncomputable section

private theorem norm_A (n : ℕ) : ‖(A n : ℂ)‖ = (A n : ℝ) := by
  change ‖((A n : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]

/-- At a nonzero complex argument even the moduli of the ordinary terms
diverge to infinity. -/
theorem ordinary_terms_norm_tendsto (z : ℂ) (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => ‖(A n:ℂ)*z^n‖) atTop atTop := by
  have hratio := Growth.normalized_log_tendsto A 35 33 sharp_log_eventually
  have hhalf := hratio.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
  have htop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hhalf,htop.eventually_ge_atTop (2*(1-log ‖z‖)),eventually_gt_atTop (1:ℕ)]
    with n hn hL hn1
  have hnR : (1:ℝ)<n := by exact_mod_cast hn1
  have hn0 : (0:ℝ)<n := by linarith
  have ha : (0:ℝ)<A n := by exact_mod_cast A_pos n
  have hnorm := norm_pos_iff.mpr hz
  have hA := (lt_div_iff₀ (mul_pos hn0 (log_pos hnR))).1 hn
  have hbase : (n:ℝ) ≤ log ((A n:ℝ)*‖z‖^n) := by
    rw [Real.log_mul ha.ne' (pow_pos hnorm n).ne', Real.log_pow]
    nlinarith only [hA, mul_le_mul_of_nonneg_left hL hn0.le]
  rw [norm_mul, norm_A, norm_pow]
  exact (le_trans (by linarith : (n:ℝ) ≤ (n:ℝ)+1) (Real.add_one_le_exp _)).trans
    ((Real.le_log_iff_exp_le (mul_pos ha (pow_pos hnorm n))).1 hbase)

theorem ordinary_not_summable (z : ℂ) (hz : z ≠ 0) :
    ¬ Summable (fun n : ℕ => (A n:ℂ)*z^n) := by
  intro hs
  have hzero := hs.tendsto_atTop_zero.norm
  have hsmall := hzero.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))
  obtain ⟨n,hn,hb⟩ := (hsmall.and ((ordinary_terms_norm_tendsto z hz).eventually_ge_atTop 1)).exists
  exact (not_lt.mpr hb) hn

theorem ordinary_summable_iff (z : ℂ) : Summable (fun n : ℕ => (A n:ℂ)*z^n) ↔ z = 0 := by
  constructor
  · intro hs
    by_contra hz
    exact ordinary_not_summable z hz hs
  · rintro rfl
    apply summable_of_ne_finset_zero (s := {0})
    intro i hi
    have hi' : i ≠ 0 := by simpa using hi
    simp [zero_pow hi']

/-- The coefficient of z^n in the exponential generating function. -/
def egfCoeff (n : ℕ) : ℂ := (A n:ℂ)/n.factorial

private theorem norm_egfCoeff (n : ℕ) : ‖egfCoeff n‖ = (A n:ℝ)/n.factorial := by
  have hf : ‖(n.factorial:ℂ)‖ = (n.factorial:ℝ) := by
    change ‖((n.factorial : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [egfCoeff,norm_div,norm_A,hf]

theorem egf_weight_summable (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ => (A n:ℝ)/n.factorial * r^n) := by
  have hroot := Growth.egf_root_tendsto_zero A 33 (Eventually.of_forall A_pos)
    (sharp_log_eventually.mono fun _ h => h.2)
  have hmul := hroot.mul_const r
  have hhalf : ∀ᶠ n : ℕ in atTop, Growth.positiveRoot n ((A n:ℝ)/n.factorial)*r < 1/2 :=
    hmul.eventually (gt_mem_nhds (by norm_num : (0:ℝ)*r < 1/2))
  have hgeom : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hgeom
  filter_upwards [hhalf,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have ha : (0:ℝ)<A n := by exact_mod_cast A_pos n
  have hf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos _
  have hab := div_pos ha hf
  rw [Real.norm_of_nonneg (mul_nonneg hab.le (pow_nonneg hr n)),
    ← Growth.positiveRoot_pow n hn0 _ hab, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Growth.positiveRoot_pos ..).le hr) hn.le n

theorem egf_absolute_summable (z : ℂ) :
    Summable (fun n : ℕ => ‖egfCoeff n*z^n‖) := by
  simpa only [norm_mul,norm_pow,norm_egfCoeff] using egf_weight_summable ‖z‖ (norm_nonneg _)

theorem egf_summable (z : ℂ) : Summable (fun n : ℕ => egfCoeff n*z^n) :=
  (egf_absolute_summable z).of_norm

/-- The complex exponential generating function. -/
def egf (z : ℂ) := ∑' n, egfCoeff n*z^n

def egfSeries : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ egfCoeff

theorem ordinary_radius_zero :
    (FormalMultilinearSeries.ofScalars ℂ (fun n => (A n:ℂ))).radius = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (A n:ℂ))
  change p.radius = 0
  by_contra hn
  have hpos : 0 < p.radius := bot_lt_iff_ne_bot.mpr hn
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  have hrR : (0:ℝ) < r := by exact_mod_cast (ENNReal.coe_pos.mp hr)
  have hz : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrR.ne'
  apply ordinary_not_summable _ hz
  apply Summable.of_norm
  have hnr : ‖((r:ℝ):ℂ)‖ = (r:ℝ) := by
    exact (Complex.norm_real (r:ℝ)).trans (Real.norm_of_nonneg hrR.le)
  change Summable (fun n : ℕ => ‖(A n:ℂ) * ((r:ℝ):ℂ)^n‖)
  simp only [norm_mul,norm_pow,hnr]
  simpa only [p, FormalMultilinearSeries.ofScalars_norm] using p.summable_norm_mul_pow hr'

theorem egf_radius_top : egfSeries.radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  simpa only [egfSeries,FormalMultilinearSeries.ofScalars_norm,norm_egfCoeff] using
    egf_weight_summable (r:ℝ) r.2

theorem egf_analyticAt (z : ℂ) : AnalyticAt ℂ egf z := by
  have hpos : 0 < egfSeries.radius := by rw [egf_radius_top]; exact ENNReal.zero_lt_top
  have hball := egfSeries.hasFPowerSeriesOnBall hpos
  have hz : z ∈ Metric.eball (0:ℂ) egfSeries.radius := by simp [egf_radius_top]
  have hh := hball.analyticAt_of_mem hz
  have heq : egfSeries.sum = egf := by
    funext x
    exact FormalMultilinearSeries.ofScalars_sum_eq egfCoeff x
  rwa [heq] at hh

theorem egf_differentiable : Differentiable ℂ egf := fun z => (egf_analyticAt z).differentiableAt

end
end Ascent.AnalyticRadius
