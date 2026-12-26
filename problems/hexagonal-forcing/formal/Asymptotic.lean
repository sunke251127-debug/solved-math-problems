import Exact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Archimedean
/-! Exact asymptotic density, deduced from the natural-number bounds. -/
namespace Hex.Honey
open Filter
open scoped Topology

theorem error_bound {k : ℕ} (t : 3 ≤ k) :
    14 ≤ 35*k-4*H k ∧ 35*k-4*H k ≤ 17 := by
  obtain ⟨_,u,v,_⟩ := main_result.2.2 k t
  omega

theorem limit : Tendsto (fun k : ℕ => (H k : ℝ)/k) atTop (𝓝 ((35:ℝ)/4)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have pos : 0 < 35-4*a := by linarith
    obtain ⟨N,hN⟩ := exists_nat_gt ((17:ℝ)/(35-4*a))
    refine eventually_atTop.2 ⟨max N 3,?_⟩
    intro k t
    obtain ⟨g,n⟩ := max_le_iff.mp t
    have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have kN : (N:ℝ) ≤ k := by exact_mod_cast g
    have m := (div_lt_iff₀ pos).mp (lt_of_lt_of_le hN kN)
    have ub : (35:ℝ)*k ≤ 4*(H k:ℝ)+17 := by exact_mod_cast (main_result.2.2 k n).2.1
    exact (lt_div_iff₀ kp).mpr (by linarith)
  · intro b hb
    refine eventually_atTop.2 ⟨3,?_⟩
    intro k t
    have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have lb : 4*(H k:ℝ)+17 < 35*(k:ℝ)+4 := by exact_mod_cast (main_result.2.2 k t).2.2.1
    have h := mul_lt_mul_of_pos_right hb kp
    exact (div_lt_iff₀ kp).mpr (by linarith)
end Hex.Honey
