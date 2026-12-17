import Patterns.DimerFactors

/-! The exceptional first step has coefficients min(n,p+1). The slope
comparison is sharp at the boundary and can fail between the two choices. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

theorem ramp (p n : ℕ) : Avoid.edge p 1 n=((min n (p+1):ℕ):ℝ) := by
  cases n with
  | zero => simp [edge_zero]
  | succ n =>
    rw [edge_value,show min (n+1) (p+1) = min n p+1 by omega]
    simp

theorem ramp_prefix (p n : ℕ) :
    2*(unitPart ⊛ Avoid.edge p 1) n=Avoid.edge p 1 n*(2*(n:ℝ)-Avoid.edge p 1 n-1) := by
  induction n with
  | zero => simp [edge_zero,convolve,unitPart]
  | succ n ih =>
    rw [unit_step,mul_add,ih]
    simp only [ramp,Nat.cast_succ]
    rcases le_or_gt (n+1) (p+1) with h|h
    · rw [min_eq_left h,min_eq_left (by omega : n ≤ p+1)]
      push_cast
      ring
    · rw [min_eq_right h.le,min_eq_right (by omega : p+1 ≤ n)]
      ring

theorem slope_ramp (p : ℕ) : Slope (Avoid.edge p 1) := by
  intro i j hij
  have hv : (i:ℝ)*Avoid.edge p 1 j ≤ (j:ℝ)*Avoid.edge p 1 i := by
    rw [ramp,ramp]
    by_cases h : i ≤ p+1
    · rw [min_eq_left h,mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left j (p+1)) (Nat.cast_nonneg _)
    rw [min_eq_right (by omega : p+1 ≤ i),min_eq_right (by omega : p+1 ≤ j)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
  have hg := (edge_kernel p (by norm_num : (0:ℝ) ≤ 1)).nn
  simp only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg (hg i) (hg j)),
    congrArg (fun x => (j:ℝ)*Avoid.edge p 1 j*x) (ramp_prefix p i),
    congrArg (fun x => (i:ℝ)*Avoid.edge p 1 i*x) (ramp_prefix p j)]

theorem slope_edge (p : ℕ) {u : ℝ} (hu : u=0 ∨ u=1) : Slope (Avoid.edge p u) := by
  rcases hu with rfl|rfl
  · simpa [Avoid.edge] using slope_step p
  exact slope_ramp p

theorem edge_fails (p : ℕ) (hp : 1 ≤ p) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ¬ Slope (Avoid.edge p u) := by
  intro h
  have hh := h 1 2 (by decide)
  have h1 : Avoid.edge p u 1=u := by simp [edge_value p 0]
  have h2 : Avoid.edge p u 2=1+u := by simp [edge_value p 1,min_eq_left hp]
  have ha : (unitPart ⊛ Avoid.edge p u) 1=0 := by
    rw [unit_step _ 0,edge_zero]
    simp [convolve,unitPart]
  have hb : (unitPart ⊛ Avoid.edge p u) 2=u := by rw [unit_step _ 1,ha,h1,zero_add]
  norm_num [moment,ha,hb,h1,h2] at hh
  nlinarith only [hh,mul_pos hu (sub_pos.mpr hu')]

end Patterns.Weighted.Dimer
