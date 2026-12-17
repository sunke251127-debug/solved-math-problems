import Patterns.DimerReflect
import Patterns.DimerEdge

/-! Elementary order operations, including the first renewal.
The one-unit displacement in the upper comparison cannot be dropped. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {X Y Z : Coeffs} {z : ℝ}

theorem mix_left (hx : Precedes X Z) (hy : Precedes Y Z) (hz : 0 ≤ z) :
    Precedes (X+z • Y) Z := by
  intro i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hx i j hij,mul_le_mul_of_nonneg_left (hy i j hij) hz]

theorem mix_right (hx : Precedes X Y) (hy : Precedes X Z) (hz : 0 ≤ z) :
    Precedes X (Y+z • Z) := by
  intro i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hx i j hij,mul_le_mul_of_nonneg_left (hy i j hij) hz]

theorem delay_kernel (hx : Kernel X) (d : ℕ) : Kernel (delay X d) := by
  refine ⟨by simp [delay,hx.zero],fun i => hx.nn _,?_⟩
  intro i j b hij
  unfold delay
  by_cases h : d ≤ i
  · rw [show j+b-d=j-d+b by omega,show i+b-d=i-d+b by omega]
    exact hx.cross _ _ _ (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : i ≤ d),hx.zero,zero_mul]
  exact mul_nonneg (hx.nn _) (hx.nn _)

theorem domino_kernel (p : ℕ) : Kernel (domino p) :=
  delay_kernel (unit_kernel.product unit_kernel) p

theorem identity_right (X : Coeffs) : X ⊛ parts unitPart 0=X := by
  rw [Length.comm]
  funext n
  simp [convolve,parts]

theorem with_free (hx : Precedes X Y) (c : ℕ) :
    Precedes (X ⊛ parts unitPart c) (Y ⊛ parts unitPart c) := by
  cases c with
  | zero => rwa [identity_right,identity_right]
  | succ c => exact hx.product (free_leg c).2

theorem start_one (p : ℕ) : Precedes (step p) (delay (Avoid.edge p 1) 1) := by
  intro i j hij
  cases i with
  | zero => simp [delay,edge_zero,(step_kernel p).zero]
  | succ i =>
    obtain _|j := j
    · omega
    simp only [delay,Nat.add_sub_cancel,step_value,ramp]
    by_cases hi : i ≤ p
    · rw [min_eq_left hi,min_eq_left (by omega : i ≤ p+1),mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show min j p ≤ min j (p+1) by omega))
        (Nat.cast_nonneg _)
    rw [min_eq_right (by omega : p ≤ i),min_eq_right (by omega : p ≤ j),
      min_eq_right (by omega : p+1 ≤ i),min_eq_right (by omega : p+1 ≤ j)]

theorem start_shift (p : ℕ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    Precedes (step p) (delay (Avoid.edge p z) 1) := by
  intro i j hij
  have h := start_one p i j hij
  have h' := (step_kernel p).to_delay 1 i j hij
  simp only [delay,Avoid.edge,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linarith only [mul_le_mul_of_nonneg_left h hz,
    mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hu)]

end Patterns.Weighted.Dimer
