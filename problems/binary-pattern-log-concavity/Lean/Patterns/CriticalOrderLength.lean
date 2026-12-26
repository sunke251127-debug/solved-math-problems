import Patterns.CriticalOrderRates

/-!
# Length ratios in the original weight

The rescaling is an increasing bijection on the right of the root.
In particular the comparison and the limits hold for every nearby
real weight. The ratio limit has e-th power e+1.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning Filter Topology Set

def parameter (t : ℝ) (e : ℕ) (z : ℝ) := radical e (z-t)

variable {e P K n : ℕ} {t z s r : ℝ} {c : Center}

theorem parameter_pos (e : ℕ) (hz : t < z) : 0 < parameter t e z :=
  radical_pos e (sub_pos.mpr hz)

theorem weight_eq (he : 0 < e) (hz : t ≤ z) :
    weight t e (parameter t e z) = z := by
  rw [weight,parameter,radical_pow he (sub_nonneg.mpr hz),add_sub_cancel]

theorem parameter_eq (t : ℝ) (he : 0 < e) (hs : 0 ≤ s) :
    parameter t e (weight t e s) = s := by
  rw [parameter,weight,add_sub_cancel_left,radical,Real.pow_rpow_inv_natCast hs he.ne']

theorem weight_strict (t : ℝ) (he : 0 < e) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    weight t e s < weight t e r ↔ s < r := by
  rw [weight,weight,add_lt_add_iff_left,pow_lt_pow_iff_left₀ hs hr he.ne']

theorem parameter_limit (t : ℝ) (he : 0 < e) :
    Tendsto (parameter t e) (𝓝[>] t) (𝓝[>] 0) := by
  have hh : Continuous (parameter t e) :=
    (radical_continuous e).comp (continuous_id.sub continuous_const)
  have ht : parameter t e t = 0 := by
    rw [parameter,sub_self,radical,Real.zero_rpow (by positivity)]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [← ht]
    exact hh.continuousAt.continuousWithinAt
  exact eventually_of_mem self_mem_nhdsWithin fun _ hz => parameter_pos _ hz

theorem weight_right (t : ℝ) (he : 0 < e) :
    Tendsto (weight t e) (𝓝[>] 0) (𝓝[>] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨(weight_limit t he).mono_left nhdsWithin_le_nhds,
    eventually_of_mem self_mem_nhdsWithin fun s hs =>
      lt_add_of_pos_right t (pow_pos (show 0 < s from hs) e)⟩

namespace Switches

variable (h : Switches P K c t)

def firstLengthAt (z : ℝ) := h.firstAt (parameter t h.e z)
def bestLengthAt (z : ℝ) := h.bestAt (parameter t h.e z)

theorem reach :
    ∀ᶠ z in 𝓝[>] t, parameter t h.e z ∈ Ioc 0 h.d ∧ t < z := by
  have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc 0 h.d := by
    simpa only [zero_add] using within h.width 0
  exact ((parameter_limit t h.order_pos).eventually hi).and
    (eventually_of_mem self_mem_nhdsWithin fun _ hz => hz)

theorem first_limit :
    Tendsto (fun z => (h.firstLengthAt z:ℝ)*parameter t h.e z)
      (𝓝[>] t) (𝓝 (rateLength h.e h.a h.b)) := by
  simpa only [firstLengthAt,firstAt,Function.comp_def,sub_zero] using
    h.firstCuts.first_asymptotic.comp (parameter_limit t h.order_pos)

theorem best_limit :
    Tendsto (fun z => (h.bestLengthAt z:ℝ)*parameter t h.e z)
      (𝓝[>] t) (𝓝 (rateLength h.e h.a (((h.e:ℝ)+1)*h.b))) := by
  simpa only [bestLengthAt,bestAt,Function.comp_def,sub_zero] using
    h.nextCuts.best_asymptotic.comp (parameter_limit t h.order_pos)

theorem ratio :
    Tendsto (fun z => (h.bestLengthAt z:ℝ)/h.firstLengthAt z)
      (𝓝[>] t) (𝓝 (radical h.e ((h.e:ℝ)+1))) := by
  have hl := rate_pos h.e h.rate.pos h.pos
  have hm := rate_pos h.e h.rate.pos (mul_pos (by positivity : 0 < (h.e:ℝ)+1) h.pos)
  have hi : rateLength h.e h.a (((h.e:ℝ)+1)*h.b) / rateLength h.e h.a h.b =
      radical h.e ((h.e:ℝ)+1) := by
    apply (pow_left_inj₀ (div_pos hm hl).le (radical_pos _ (by positivity)).le h.order_pos.ne').mp
    rw [div_pow,rate_pow h.order_pos h.rate.pos (mul_pos (by positivity) h.pos),
      rate_pow h.order_pos h.rate.pos h.pos,radical_pow h.order_pos (by positivity)]
    have ha := h.rate.pos
    have hb := h.pos
    field_simp
  have hh := h.best_limit.div h.first_limit hl.ne'
  rw [hi] at hh
  apply hh.congr'
  filter_upwards [h.reach] with z hz
  exact mul_div_mul_right _ _ hz.1.1.ne'

theorem usual (hne : second (quotient c) t ≠ 0) :
    Tendsto (fun z => (h.bestLengthAt z:ℝ)/h.firstLengthAt z) (𝓝[>] t) (𝓝 2) := by
  have he := (h.leading.order_one h.rate.zero).mpr hne
  simpa [radical,he,one_add_one_eq_two] using h.ratio

end Switches

end Patterns.Weighted.CriticalOrder
