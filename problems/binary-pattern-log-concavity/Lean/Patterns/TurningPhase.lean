import Patterns.TurningFactor
import Patterns.TurningGrowth

/-!
# A constant shift for the inverse of each sequence

For a root r n the positive leading constant is c. We show convergence
of both n (n (r n-t)-c) and n - c/(r n-t). This additional order is
necessary for a bounded error in the predicted integer length.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Filter Topology Set

variable {t a b c d : ℝ} {N : ℕ} {r : ℕ → ℝ} {F : Point → ℝ} {f : Fraction}

theorem Regular.moving (h : Regular t F) (hr : Tendsto r atTop (𝓝 t))
    (hc : Tendsto (fun n : ℕ => (n:ℝ)*(r n-t)) atTop (𝓝 c)) :
    ∃ e, Tendsto (fun n : ℕ => (n:ℝ)*(F (r n,invN n)-F (origin t))) atTop (𝓝 e) := by
  obtain ⟨u,v,hu,hv,he⟩ := h.variation
  let p (n : ℕ) : Pair := ((r n,invN n),origin t)
  have hp : Tendsto p atTop (𝓝 (diagonal t)) :=
    (hr.prodMk_nhds invN_tendsto).prodMk_nhds tendsto_const_nhds
  refine ⟨_,((hc.mul (hu.tendsto.comp hp)).add (hv.tendsto.comp hp)).congr' ?_⟩
  filter_upwards [hp.eventually he,eventually_gt_atTop 0] with n hn hl
  change F (r n,invN n) - F (origin t) = (r n - t)*u (p n) + (invN n - 0)*v (p n) at hn
  change (n:ℝ)*(r n-t)*u (p n) + v (p n) = _
  rw [hn,sub_zero,mul_add,← mul_assoc,← mul_assoc,invN]
  have hi : (n:ℝ) * (1 / n) = 1 := by field_simp
  rw [hi,one_mul]

structure Phase (t c : ℝ) (r : ℕ → ℝ) (q : ℝ) : Prop where
  second : Tendsto (fun n : ℕ => (n:ℝ)*((n:ℝ)*(r n-t)-c)) atTop (𝓝 (c*q))
  inverse : Tendsto (fun n : ℕ => (n:ℝ)-c/(r n-t)) atTop (𝓝 q)

theorem Rate.phase (h : Rate f t a) (hr : Cuts t d N r (b/a))
    (hb : Regular t F) (h₀ : F (origin t) = b) (hp : 0 < b)
    (he : ∀ᶠ n in atTop, test f F (r n,invN n) = 0) :
    ∃ q, Phase t (b/a) r q := by
  obtain ⟨A,hA,ha,hi⟩ := h.factor
  have hc := div_pos hp h.pos
  have hg : Regular t (fun x => F x / A x.1) := hb.div hA (ha ▸ h.pos.ne')
  have hu : Tendsto (fun n => A (r n)) atTop (𝓝 a) := by
    rw [← ha]
    exact hA.continuous.tendsto.comp (show Tendsto (fun n => (r n,invN n)) atTop
      (𝓝 (origin t)) from hr.limit.prodMk_nhds invN_tendsto)
  obtain ⟨e,hl⟩ := hg.moving hr.limit hr.displacement
  have hs : Tendsto (fun n : ℕ => (n:ℝ)*((n:ℝ)*(r n-t)-(b/a))) atTop (𝓝 e) := by
    apply hl.congr'
    filter_upwards [he,eventually_gt_atTop 0,hu.eventually_ne h.pos.ne'] with n hn hn' hm
    change first f (r n) + invN n * F (r n,invN n) = 0 at hn
    rw [hi] at hn
    have hf : F (r n,invN n) / A (r n) = (n:ℝ)*(r n-t) := by
      unfold invN at hn ⊢
      field_simp at hn
      apply (div_eq_iff hm).mpr
      linear_combination hn
    rw [hf,h₀,show A (origin t).1 = a from ha]
  refine ⟨e/(b/a),?_,?_⟩
  · rw [mul_div_cancel₀ _ hc.ne']
    exact hs
  apply (hs.div hr.displacement hc.ne').congr'
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have he' := (sub_pos.mpr (hr.inside n hn).1).ne'
  simp only [Pi.div_apply]
  field_simp

end Patterns.Weighted.Turning
