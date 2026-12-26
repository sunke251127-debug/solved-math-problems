import Patterns.FifthReal

/-!
# Endpoints of the continuous length rule

At the lower endpoint the roots pass every integer. At the other
endpoint the reciprocal weight vanishes and only a quadratic factor
can change sign on the positive half-line.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Filter Topology

variable {t z : ℝ}

theorem X_continuous (ht : 0 < t) (he : septic t = 0) : ContinuousOn X (Ioi t) := by
  intro z hz
  have hz' : 0 < z := ht.trans hz
  have hp := (X_spec ht he hz).1
  have hc (x : ℝ) : Tendsto (fun w => R x (1/w)) (𝓝[Ioi t] z) (𝓝 (R x (1/z))) :=
    ((continuous x).continuousAt.tendsto.comp (tendsto_const_nhds.div
      tendsto_id hz'.ne')).mono_left nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro a ha
    rcases le_or_gt a 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact h.trans_lt (X_spec ht he hw).1
    have e := (X_sign ht he hz h).1.mpr ha
    filter_upwards [self_mem_nhdsWithin, (hc a).eventually_const_lt e] with w hw h'
    exact (X_sign ht he hw h).1.mp h'
  · intro b hb
    have h := hp.trans hb
    have e := (X_sign ht he hz h).2.mpr hb
    filter_upwards [self_mem_nhdsWithin, (hc b).eventually_lt_const e] with w hw h'
    exact (X_sign ht he hw h).2.mp h'

theorem X_diverges (ht : 0 < t) (he : septic t = 0) :
    Tendsto X (𝓝[>] t) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨i,hi⟩ := exists_nat_gt b
  have hs : ∀ᶠ w in 𝓝[>] t, w < switch i :=
    (gt_mem_nhds (switch_gt ht he i)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with w hw hw'
  have h := X_anti ht he hw (switch_gt ht he i) hw'
  rw [X_at_switch ht he] at h
  exact hi.le.trans ((Nat.cast_le.mpr (by omega : i ≤ i+12)).trans h.le)

def alpha : ℝ := (7 + Real.sqrt 241)/2

theorem alpha_spec : 11 < alpha ∧ alpha < 12 ∧ R alpha 0 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 241)
  have hp := Real.sqrt_nonneg 241
  rw [at_zero]
  refine ⟨?_,?_,mul_eq_zero_of_right _ ?_⟩ <;> unfold alpha <;> nlinarith

theorem X_above (ht : 0 < t) (he : septic t = 0) (hz : t < z) : alpha < X z := by
  have hz' := ht.trans hz
  have ha : 0 < alpha := lt_trans (by norm_num) alpha_spec.1
  apply (X_sign ht he hz ha).1.mp
  exact alpha_spec.2.2.ge.trans_lt
    (strict ha.le (by simp) (show 0 ≤ 1/z by positivity) (by positivity))

theorem X_limit : Tendsto X atTop (𝓝 alpha) := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop t] with z hz
    exact ha.trans (X_above ht he hz)
  · intro b hb
    have ha : 0 < alpha := lt_trans (by norm_num) alpha_spec.1
    have h := later le_rfl ha hb alpha_spec.2.2.le
    have hc : Tendsto (fun z : ℝ => R b (1/z)) atTop (𝓝 (R b 0)) :=
      (continuous b).continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop t,hc.eventually_lt_const h] with z hz hz'
    exact (X_sign ht he hz (ha.trans hb)).2.mp hz'

end Patterns.Weighted.Fifth.Steps
