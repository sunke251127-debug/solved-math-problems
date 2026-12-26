import Patterns.TurningGrowth
import Patterns.TurningMinima

/-!
# The value at the winning length

Along any scale n (z-t) → L > 0 the quadratic coefficient of
G - D is C / L² - a / L. This is minimized at L = 2 C / a,
twice the asymptotic threshold for the first failure.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

variable {P K N : ℕ} {c : Center} {t a d L : ℝ} {v w : ℕ → ℝ}

def bestValue (c : Center) (N : ℕ) (w : ℕ → ℝ) (z : ℝ) : ℝ :=
  trial c z (bestLength N w z)

theorem within (hd : 0 < d) (t : ℝ) : ∀ᶠ z in 𝓝[>] t, z ∈ Ioc t (t+d) :=
  eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right _ hd)) fun _ hz => Ioo_subset_Ioc_self hz

namespace Ladder

variable (h : Ladder P K c t a d N v w)
include h

theorem ratio :
    Tendsto (fun z => (bestLength N w z:ℝ) / firstLength N v z) (𝓝[>] t) (𝓝 2) := by
  have hp := h.pos
  have ha := h.rate.pos
  have hh := h.nextCuts.best_asymptotic.div h.firstCuts.first_asymptotic (by positivity)
  rw [show 2 * second (quotient c) t / a / (second (quotient c) t / a) = 2 by field_simp] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_div_mul_right _ _ (sub_pos.mpr (show t < z from hz)).ne'

theorem along {f : ℝ → ℕ} (hf : Tendsto f (𝓝[>] t) atTop) (hl : 0 < L)
    (hs : Tendsto (fun z => (f z:ℝ)*(z-t)) (𝓝[>] t) (𝓝 L)) :
    Tendsto (fun z => (trial c z (f z)-reference P K z)/(z-t)^2) (𝓝[>] t)
      (𝓝 (second (quotient c) t/L^2 - a/L)) := by
  have ht : Tendsto id (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
  have hu : Tendsto (fun z => invN (f z)/(z-t)) (𝓝[>] t) (𝓝 (1/L)) := by
    apply (tendsto_const_nhds.div hs hl.ne').congr'
    filter_upwards with z
    simp only [Pi.div_apply,invN,div_eq_mul_inv,mul_inv_rev]
    ring
  have hv : Tendsto (fun z => oneCoeff (quotient c) (z,invN (f z))) (𝓝[>] t)
      (𝓝 (second (quotient c) t)) :=
    (regular_one _ h.rate.den).continuous.tendsto.comp
      (show Tendsto (fun z => (z,invN (f z))) (𝓝[>] t) (𝓝 (origin t)) from
        ht.prodMk_nhds (invN_tendsto.comp hf))
  have hh := hu.mul (h.rate.slope.add (hu.mul hv))
  rw [show 1/L * (-a + 1/L * second (quotient c) t) =
    second (quotient c) t/L^2 - a/L by field_simp; ring] at hh
  apply hh.congr'
  filter_upwards [hf.eventually (eventually_ge_atTop N),within h.width t] with z hn hz
  have he := (h.identities z (Ioc_subset_Icc_self hz) _ hn).limit
  rw [h.target.right h.root_pos h.root hz.1.le] at he
  simp only [he,limitTest,test]
  have hne := (sub_pos.mpr hz.1).ne'
  field_simp

theorem value :
    Tendsto (fun z => (bestValue c N w z-reference P K z)/(z-t)^2)
      (𝓝[>] t) (𝓝 (-(a^2)/(4*second (quotient c) t))) := by
  have hg : Tendsto (bestLength N w) (𝓝[>] t) atTop :=
    h.nextCuts.grows (eventually_of_mem self_mem_nhdsWithin fun _ hx =>
      (h.nextCuts.best hx).toBracket)
  have ha := h.rate.pos
  have hc := h.pos
  have hh := h.along hg (by positivity) h.nextCuts.best_asymptotic
  rw [show second (quotient c) t/(2*second (quotient c) t/a)^2 -
    a/(2*second (quotient c) t/a) = -(a^2)/(4*second (quotient c) t) by field_simp; ring] at hh
  exact hh

end Ladder
end Patterns.Weighted.Turning
