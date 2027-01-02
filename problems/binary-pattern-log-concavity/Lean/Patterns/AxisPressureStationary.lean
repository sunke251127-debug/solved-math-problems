import Patterns.AxisPressureTransfer
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A stationary point identifies any subsequential limit

At a limiting maximizing score a per unit length, changing
the radius cannot raise log x minus a times the pressure.
Its derivative therefore vanishes at the original radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Filter Topology Set

variable {p : ℕ} {x z a : ℝ}

def speed (p : ℕ) (z x : ℝ) := Density.slope p x (share p x z)

theorem speed_pos (hp : 2 ≤ p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    0 < speed p z x := by
  have h₀ : 0 < p := by omega
  obtain ⟨he,he'⟩ := share_bounds h₀ hx h hz
  have hc : 0 ≤ cost p := by
    have ht : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold cost
    linarith
  have h₁ := geom_pos hx h
  have h₂ := mean_nonneg h₀ hx h
  have h₃ := sub_pos.mpr he'
  unfold speed Density.slope
  positivity

theorem stationary (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hm : IsLocalMax (objective p z a) x) :
    a * speed p z x = 1 := by
  have hb := base_pos hp hx h hz
  have hh := ((base_deriv hp hx h hz).log hb.ne').const_mul a
  have hd := (Real.hasDerivAt_log hx.ne').sub hh
  have he := hm.hasDerivAt_eq_zero hd
  unfold speed
  field_simp at he
  linarith only [he]

variable {Z : ℝ} (m : Model Z) {u : ℕ → ℕ}

theorem local_max (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z)
    (hu : Tendsto u atTop atTop) (ha : Tendsto (score m p x ∘ u) atTop (𝓝 a)) :
    IsLocalMax (objective p m.z a) x := by
  have ht (y : ℝ) : Tendsto (fun i => objective p m.z (score m p x (u i)) y) atTop
      (𝓝 (objective p m.z a y)) :=
    tendsto_const_nhds.sub (ha.mul_const (pressure p m.z y))
  change ∀ᶠ y in 𝓝 x, objective p m.z a y ≤ objective p m.z a x
  filter_upwards [Ioo_mem_nhds hx h] with y hy
  have hl := ((height_limit m hp hx h hz).comp hu).add (ht y)
  have hr := ((height_limit m hp hy.1 hy.2 hz).comp hu).add (ht x)
  have he : (0 + objective p m.z a y) - (0 + objective p m.z a x) ≤ 0 := by
    apply le_of_tendsto (hl.sub hr)
    filter_upwards [hu.eventually (eventually_ge_atTop 1)] with i hi
    exact sub_nonpos.mpr (transfer m hp hx h hz hy.1 hy.2 hi)
  simpa only [zero_add,sub_nonpos] using he

end Patterns.Weighted.AxisPressure
