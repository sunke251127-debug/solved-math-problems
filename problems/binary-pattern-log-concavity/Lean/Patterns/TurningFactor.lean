import Patterns.TurningLaw

/-!
# Removing the first-order zero in the weight

Dividing the numerator polynomial by z - t produces a continuous
coefficient even on the root itself. Its two-point expansion will
determine the constant term in the inverse switching law.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Polynomial Filter Topology

variable {t a : ℝ} {f : Fraction}

theorem power_factor (t : ℝ) (n : ℕ) :
    ∃ h : ℝ → ℝ, Regular t (fun x => h x.1) ∧ ∀ z, z^n - t^n = (z-t)*h z := by
  induction n with
  | zero => exact ⟨fun _ => 0,Regular.const _,by simp⟩
  | succ n ih =>
    obtain ⟨h,hr,he⟩ := ih
    refine ⟨fun z => z*h z + t^n,(Regular.fst.mul hr).add (Regular.const _),?_⟩
    intro z
    rw [pow_succ,pow_succ]
    linear_combination z * he z

theorem weight_factor (t : ℝ) (p : ℚ[X]) :
    ∃ h : ℝ → ℝ, Regular t (fun x => h x.1) ∧ ∀ z, aeval z p - aeval t p = (z-t)*h z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨h,hr,he⟩ := hp
    obtain ⟨g,hg,hg'⟩ := hq
    refine ⟨fun z => h z + g z,hr.add hg,?_⟩
    intro z
    rw [map_add,map_add]
    linear_combination he z + hg' z
  | monomial n q =>
    obtain ⟨h,hr,he⟩ := power_factor t n
    refine ⟨fun z => (algebraMap ℚ ℝ q)*h z,(Regular.const _).mul hr,?_⟩
    intro z
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    linear_combination (algebraMap ℚ ℝ q) * he z

theorem Rate.factor (h : Rate f t a) :
    ∃ A : ℝ → ℝ, Regular t (fun x => A x.1) ∧ A t = a ∧
      ∀ z, first f z = -(z-t)*A z := by
  have hd := f.step_nonzero h.den
  rw [pair_zero] at hd
  have hz := h.zero
  rw [first,Fraction.val,pair_zero,pair_zero] at hz
  have hp := (div_eq_zero_iff.mp hz).resolve_right hd
  obtain ⟨g,hg,he⟩ := weight_factor t (f.step.top.coeff 0)
  let A (z : ℝ) := (-1)*g z / aeval z (f.step.bot.coeff 0)
  have hr : Regular t (fun x => A x.1) :=
    ((Regular.const _).mul hg).div (regular_single _) hd
  have hi (z : ℝ) : first f z = -(z-t)*A z := by
    have hn := he z
    rw [hp,sub_zero] at hn
    rw [first,Fraction.val,pair_zero,pair_zero,hn]
    unfold A
    ring
  refine ⟨A,hr,?_,hi⟩
  have ht : Tendsto (fun z : ℝ => (z,(0:ℝ))) (𝓝[>] t) (𝓝 (origin t)) :=
    (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have ha : Tendsto (fun z => first f z / (z-t)) (𝓝[>] t) (𝓝 (-A t)) := by
    apply (hr.continuous.tendsto.comp ht).neg.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz'
    change -A z = _
    rw [hi]
    have hu := (sub_pos.mpr (show t < z from hz')).ne'
    field_simp
  exact neg_injective (tendsto_nhds_unique ha h.slope)

end Patterns.Weighted.Turning
