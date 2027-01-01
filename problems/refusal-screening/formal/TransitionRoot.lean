import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! The root fixing the asymptotic coefficient and its extremal property. -/
namespace Screening.Transition

noncomputable def cubic (x : ℝ) := 8*x^3-12*x^2+3

theorem root_exists : ∃ x : ℝ, 2/3 < x ∧ x < 17/25 ∧ cubic x = 0 := by
  have h : Continuous cubic := by unfold cubic; fun_prop
  have e : 0 < cubic (2/3) := by unfold cubic; norm_num
  have d : cubic (17/25) < 0 := by unfold cubic; norm_num
  obtain ⟨x,⟨p,q⟩,r⟩ := intermediate_value_Icc'
    (show (2:ℝ)/3 ≤ 17/25 by norm_num) h.continuousOn (show (0:ℝ) ∈
      Set.Icc (cubic (17/25)) (cubic (2/3)) from ⟨d.le,e.le⟩)
  refine ⟨x,lt_of_le_of_ne p ?_,lt_of_le_of_ne q ?_,r⟩
  · intro u
    rw [u,r] at e
    exact lt_irrefl _ e
  intro u
  rw [u] at r
  exact d.ne r

theorem root_coefficient {x : ℝ} (h : cubic x = 0) :
    24*x*((1-x)^2/2)=1-4*(1-x)^3 := by
  unfold cubic at h
  linarith only [h]

theorem coefficient_bound {x z : ℝ} (h : cubic x = 0) (hx : x < 1) (hz : z ≤ 1) :
    1-4*(1-z)^3 ≤ 24*z*((1-x)^2/2) := by
  have b : 0 ≤ 3-z-2*x := by linarith only [hx,hz]
  unfold cubic at h
  linarith only [h,mul_nonneg (sq_nonneg (z-x)) b]

theorem linear_range {x c : ℝ} (hx : 2/3 ≤ x) (hy : x ≤ 17/25)
    (eq : x*c = x^2-x+1/2+(1-x)^2/2) :
    2/5 ≤ c ∧ c ≤ 3/5 := by
  have hp : 0 < x := by linarith only [hx]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [eq,sq_nonneg (5*x-4)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [eq,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),hx]

end Screening.Transition
