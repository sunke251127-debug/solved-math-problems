import Patterns.AxisPressureSensitivity
import Patterns.AxisPressureConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Motion of the mode between two radii

A single accepted score band after an arbitrary fixed
lower cutoff is sufficient. Both modes eventually lie
above that cutoff for fixed positive radii.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Filter Topology Set

variable {Z : ℝ} {m : Model Z} {p K : ℕ} {x y z D : ℝ}

def Rows (m : Model Z) (p K : ℕ) (D : ℝ) : Prop :=
  ∀ n, 1 ≤ n → Solid (mainRow m p n) ∧ Accepts K D (mainRow m p n)

theorem increasing (hp : 2 ≤ p) (hz : 0 < z) :
    StrictMonoOn (base p z) (Ioo 0 1) := by
  have hp' : 0 < p := by omega
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun a ha => (base_deriv hp' ha.1 ha.2 hz).continuousAt.continuousWithinAt
  intro x hx
  have hh : x ∈ Ioo (0:ℝ) 1 := interior_subset hx
  obtain ⟨hx,h⟩ := hh
  rw [(base_deriv hp' hx h hz).deriv]
  exact div_pos (mul_pos (speed_pos hp hx h hz) (base_pos hp' hx h hz)) hx

theorem wins (m : Model Z) (hp : 0 < p) (hx : 0 < x) (h : x < 1)
    (hz : 0 < m.z) (n : ℕ) :
    Wins (mainRow m p n) (base p m.z x) (mode m p (price p m.z x) n) :=
  ⟨mode_pos m p n (price_pos hp hx h hz),term_le m p (price p m.z x) n⟩

theorem Rows.move (h : Rows m p K D) (hp : 2 ≤ p) (hz : 0 < m.z) (hd : 0 < D)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∀ᶠ n in atTop,
      D * base p m.z x * (score m p x n - score m p y n - 1/n) ≤
        score m p x n * (base p m.z y - base p m.z x) := by
  have hp' : 0 < p := by omega
  have h₁ := hxy.trans hy
  have h₂ := hx.trans hxy
  have hb := base_pos hp' hx h₁ hz
  have hc := increasing hp hz ⟨hx,h₁⟩ ⟨h₂,hy⟩ hxy
  filter_upwards [eventually_large m hp h₂ hy hz K,eventually_ge_atTop 1] with n hk hn
  have he := sensitivity hd hb hc.le (h n hn).2 (h n hn).1
    (wins m hp' hx h₁ hz n) (wins m hp' h₂ hy hz n) (by omega)
  unfold score
  rw [← sub_div,← sub_div,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he (by positivity)

end Patterns.Weighted.AxisPressure
