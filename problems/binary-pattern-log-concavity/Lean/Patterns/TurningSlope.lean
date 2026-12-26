import Patterns.TurningLaw
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A limit for derivatives along the cut points

Use exact two-point differences in the weight variable, uniformly
near the diagonal. Take the inner limit at each fixed length before
letting the length tend to infinity.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Filter Topology Set

variable {t a b : ℝ} {F : Point → ℝ} {w u : ℕ → ℝ} {Q : ℕ → ℝ → ℝ}

theorem derivative_of_slopes {r s : Pair → ℝ}
    (hr : Tendsto r (𝓝 (diagonal t)) (𝓝 (-a)))
    (hl : ∀ᶠ p in 𝓝 (diagonal t), slopeLaw F r s p)
    (hw : Tendsto w atTop (𝓝 t)) (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hd : ∀ᶠ n in atTop, DifferentiableAt ℝ (Q n) (w n))
    (he : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w n), Q n z = u n * F (z,invN n)) :
    Tendsto (fun n => deriv (Q n) (w n) / u n) atTop (𝓝 (-a)) := by
  let p (z : ℝ) (n : ℕ) : Pair := ((z, invN n),(w n,invN n))
  have hp : Tendsto (fun x : ℝ × ℕ => p x.1 x.2) (around t) (𝓝 (diagonal t)) :=
    (tendsto_pair t).prodMk_nhds ((hw.prodMk_nhds invN_tendsto).comp tendsto_snd)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hx := (Metric.tendsto_nhds.mp hr (ε/2) (half_pos hε)).and hl
  obtain ⟨N,hN⟩ := Joint.rectangle (p:=fun z n =>
    dist (r (p z n)) (-a) < ε/2 ∧ slopeLaw F r s (p z n)) (hp.eventually hx)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hN
  filter_upwards [hu,hd,he,eventually_ge_atTop N,
    Metric.tendsto_nhds.mp hw δ hδ] with n hn hd' he' hN' hw'
  have hi := (hd'.hasDerivAt.tendsto_slope.div_const (u n)).dist
    (tendsto_const_nhds (x:=-a))
  refine lt_of_le_of_lt (le_of_tendsto hi ?_) (half_lt_self hε)
  have hb : ∀ᶠ z in 𝓝 (w n), dist z t < δ :=
    (continuousAt_id.dist continuousAt_const).eventually (gt_mem_nhds hw')
  filter_upwards [self_mem_nhdsWithin,hb.filter_mono nhdsWithin_le_nhds,
    he'.filter_mono nhdsWithin_le_nhds] with z hz hz' hez
  obtain ⟨hr',hl'⟩ := hh hz' n hN'
  have hz₀ : z - w n ≠ 0 := sub_ne_zero.mpr hz
  change F (z,invN n) - F (w n,invN n) =
    (z - w n) * r (p z n) + (invN n - invN n) * s (p z n) at hl'
  rw [sub_self,zero_mul,add_zero] at hl'
  have hs : slope (Q n) (w n) z / u n = r (p z n) := by
    rw [slope_def_field,hez,he'.self_of_nhds,← mul_sub,hl']
    field_simp
  change dist (slope (Q n) (w n) z / u n) (-a) ≤ _
  rw [hs]
  exact hr'.le

theorem Crossing.derivative (h : Crossing t a b F)
    (hw : Tendsto w atTop (𝓝 t)) (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hd : ∀ᶠ n in atTop, DifferentiableAt ℝ (Q n) (w n))
    (he : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (w n), Q n z = u n * F (z,invN n)) :
    Tendsto (fun n => deriv (Q n) (w n) / u n) atTop (𝓝 (-a)) := by
  obtain ⟨r,s,hr,_,hl⟩ := h.slopes
  exact derivative_of_slopes hr hl hw hu hd he

end Patterns.Weighted.Turning
