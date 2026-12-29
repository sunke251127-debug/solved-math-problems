import CrossingPoint
import Mathlib.Tactic.LinearCombination

/-! Small roots of the recurrence for the lowest coefficient. The
interval consists of exact rational inequalities over the reals. -/
namespace Hex.Honey.Low
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

theorem small_zero : ∃ x : ℝ, (12660:ℝ)/1000000 ≤ x ∧ x ≤ 12661/1000000 ∧
    1+x^2=79*x := by
  let f : ℝ → ℝ := fun x => 79*x-(1+x^2)
  have c : Continuous f := by unfold f;fun_prop
  obtain ⟨x,h,w⟩ := intermediate_value_Icc (show (12660:ℝ)/1000000 ≤ 12661/1000000 by norm_num)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [f],by norm_num [f]⟩)
  exact ⟨x,h.1,h.2,(sub_eq_zero.mp w).symm⟩

def q : ℝ := small_zero.choose
def τ : ℝ := (1+q)/9
def σ : ℝ := τ/(1-q)

theorem q_low : (12660:ℝ)/1000000 ≤ q := small_zero.choose_spec.1
theorem q_high : q ≤ 12661/1000000 := small_zero.choose_spec.2.1
theorem q_root : 1+q^2=79*q := small_zero.choose_spec.2.2
theorem q_pos : 0<q := by linarith [q_low]
theorem q_lt : q<1 := by linarith [q_high]
theorem q_78 : q≤1/78 := by linarith [q_high]
theorem tau_pos : 0<τ := by unfold τ;linarith [q_pos]
theorem tau_lt : τ<1 := by unfold τ;linarith [q_lt]
theorem tau_sq : τ^2=q := by
  unfold τ
  linear_combination q_root / 81
theorem tau_eq : 1+q=9*τ := by unfold τ;ring
theorem sigma_pos : 0<σ := div_pos tau_pos (sub_pos.mpr q_lt)
theorem sigma_eq : σ*(1-q)=τ := div_mul_cancel₀ _ (sub_pos.mpr q_lt).ne'
theorem sigma_sq : 77*σ^2=1 := by
  have h : (1-q)^2=77*q := by linear_combination q_root
  unfold σ
  rw [div_pow,tau_sq,h]
  field_simp [q_pos.ne']
theorem sigma_factor : 77*(1+q)*σ=9*(1-q) := by
  rw [tau_eq,← sigma_eq]
  linear_combination (9*(1-q))*sigma_sq

end
end Hex.Honey.Low
