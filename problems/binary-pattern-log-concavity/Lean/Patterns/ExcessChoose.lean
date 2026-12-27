import Patterns.ExcessScale
import Patterns.HermiteRateSequences

/-!
# Limits of rescaled binomial coefficients

Since the number of selected objects is fixed, a Pascal
identity suffices. No positivity of a truncated falling
factorial is assumed, even for small indices.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite

variable {b k : ℕ → ℕ} {q : ℕ → ℝ}

theorem next_scaled (x : ℝ) (n j : ℕ) :
    scaled x n (j+1) = scaled x n j * ((n:ℝ)*x-j*x)/((j:ℝ)+1) := by
  have h := Nat.add_one_mul_choose_eq n j
  rw [Nat.choose_succ_succ'] at h
  have hc : ((n:ℝ)+1)*(n.choose j:ℝ) =
      ((n.choose j:ℝ)+(n.choose (j+1):ℝ))*((j:ℝ)+1) := by exact_mod_cast h
  have hp : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    linarith only [hc]
  rw [scaled,scaled,pow_succ,eq_div_iff (by positivity),
    show (n.choose (j+1):ℝ)*(x^j*x)*((j:ℝ)+1) =
      (n.choose (j+1):ℝ)*((j:ℝ)+1)*x^j*x by ring,hp]
  ring

theorem scaled_limit (hq : Tendsto q atTop (𝓝 0))
    (hb : Tendsto (fun i => (b i:ℝ) * q i) atTop (𝓝 1)) (j : ℕ) :
    Tendsto (fun i => scaled (q i) (b i) j) atTop (𝓝 (unitMass j)) := by
  induction j with
  | zero =>
    simp only [scaled,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,unitMass,
      Nat.factorial_zero,div_one]
    exact tendsto_const_nhds
  | succ j ih =>
    have hl := hb.sub ((tendsto_const_nhds (x:=(j:ℝ))).mul hq)
    rw [mul_zero,sub_zero] at hl
    have hh := (ih.mul hl).div_const ((j:ℝ)+1)
    rw [mul_one,show unitMass j/((j:ℝ)+1) = unitMass (j+1) by
      rw [unitMass,unitMass,Nat.factorial_succ]
      push_cast
      field_simp] at hh
    simpa only [next_scaled] using hh

theorem inverse_limit (hk : Tendsto k atTop atTop) :
    Tendsto (fun i => (k i:ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using
    (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hk)

theorem shifted_limit (hk : Tendsto k atTop atTop) (C : ℕ)
    (hb : ∀ i, b i ≤ k i+C ∧ k i ≤ b i+C) :
    Tendsto (fun i => (b i:ℝ)*(k i:ℝ)⁻¹) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(C:ℝ))).mul (inverse_limit hk)
  rw [mul_zero] at h
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).add h
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
    have hi' : 0 < (k i:ℝ) := by exact_mod_cast hi
    have hh : (k i:ℝ) ≤ b i+C := by exact_mod_cast (hb i).2
    linarith only [mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hi'.le),mul_inv_cancel₀ hi'.ne']
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  have hi' : 0 < (k i:ℝ) := by exact_mod_cast hi
  have hh : (b i:ℝ) ≤ k i+C := by exact_mod_cast (hb i).1
  linarith only [mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hi'.le),mul_inv_cancel₀ hi'.ne']

end Patterns.Weighted.Excess
