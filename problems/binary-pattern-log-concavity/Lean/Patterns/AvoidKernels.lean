import Patterns.LengthFailure
import Patterns.WeightedRows

/-! At weight zero the step distribution is the convolution of
an unrestricted length with a capped length. The first step may
also have a free boundary of arbitrary nonnegative weight. -/

noncomputable section
namespace Patterns.Weighted.Avoid
open Finset Conv Length
local infixr:67 " ⊛ " => convolve

def step (p : ℕ) := capped p ⊛ unitPart

def edge (p : ℕ) (e : ℝ) := step p + e • unitPart

theorem step_kernel (p : ℕ) : Kernel (step p) :=
  (capped_kernel p).product unit_kernel

theorem step_value (p n : ℕ) : step p (n+1) = (min n p:ℕ) := by
  induction n with
  | zero =>
    rw [step,Length.comm,unit_step,(unit_kernel.product (capped_kernel p)).zero]
    simp [capped]
  | succ n ih =>
    unfold step at ih ⊢
    rw [Length.comm,unit_step,Length.comm unitPart (capped p),ih,capped]
    by_cases h : n+1 ≤ p
    · rw [if_pos (by omega),min_eq_left h,min_eq_left (by omega : n ≤ p)]
      push_cast
      rfl
    · rw [if_neg (by omega),min_eq_right (by omega : p ≤ n+1),
        min_eq_right (by omega : p ≤ n),add_zero]

theorem edge_value (p n : ℕ) (e : ℝ) : edge p e (n+1) = (min n p:ℕ) + e := by
  simp [edge,step_value,unitPart]

theorem edge_zero (p : ℕ) (e : ℝ) : edge p e 0 = 0 := by
  simp [edge,(step_kernel p).zero,unit_kernel.zero]

theorem edge_kernel (p : ℕ) {e : ℝ} (he : 0 ≤ e) : Kernel (edge p e) := by
  have h (i : ℕ) : 0 ≤ edge p e i := by
    cases i with
    | zero => rw [edge_zero]
    | succ i => rw [edge_value]; positivity
  refine ⟨edge_zero p e,h,?_⟩
  intro i j d hij
  cases i with
  | zero => rw [edge_zero,zero_mul]; exact mul_nonneg (h _) (h _)
  | succ i =>
    obtain _|j := j
    · omega
    rw [show i+1+d=i+d+1 by omega,show j+1+d=j+d+1 by omega]
    simp only [edge_value]
    have h₁ := (step_kernel p).cross (i+1) (j+1) d hij
    rw [show i+1+d=i+d+1 by omega,show j+1+d=j+d+1 by omega] at h₁
    simp only [step_value] at h₁
    have h₂ : (min i p:ℕ)+(min (j+d) p:ℕ) ≤ min (i+d) p+min j p := by omega
    have h₃ := (Nat.cast_le.mpr h₂ : ((min i p+min (j+d) p:ℕ):ℝ) ≤ _)
    rw [Nat.cast_add,Nat.cast_add] at h₃
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃ he]

theorem unit_edge (p : ℕ) (e : ℝ) : Precedes unitPart (edge p e) := by
  intro i j hij
  cases i with
  | zero => rw [edge_zero,unit_kernel.zero,mul_zero,zero_mul]
  | succ i =>
    obtain _|j := j
    · omega
    simp only [unitPart,Nat.succ_ne_zero,if_false,one_mul,edge_value]
    exact add_le_add_left (by exact_mod_cast (show min i p ≤ min j p by omega)) e

theorem edge_step (p : ℕ) {e : ℝ} (he : 0 ≤ e) : Precedes (edge p e) (step p) := by
  intro i j hij
  cases i with
  | zero => rw [edge_zero,(step_kernel p).zero,mul_zero,zero_mul]
  | succ i =>
    obtain _|j := j
    · omega
    simp only [edge_value,step_value]
    have ht : ((min i p:ℕ):ℝ) ≤ (min j p:ℕ) := by exact_mod_cast (show min i p ≤ min j p by omega)
    linarith only [mul_le_mul_of_nonneg_left ht he]

theorem unit_step_order (p : ℕ) : Precedes unitPart (step p) := by
  simpa [edge] using unit_edge p 0

theorem step_dominated (p : ℕ) {e : ℝ} (he : 0 ≤ e) (n : ℕ) :
    ((p:ℝ)+e)*step p n ≤ (p:ℝ)*edge p e n := by
  cases n with
  | zero => rw [(step_kernel p).zero,edge_zero,mul_zero,mul_zero]
  | succ n =>
    rw [step_value,edge_value]
    linarith only [mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (min_le_right n p) : ((min n p:ℕ):ℝ) ≤ p) he]

end Patterns.Weighted.Avoid
