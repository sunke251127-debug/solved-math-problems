import Patterns.AxisFlowTailOptima
import Patterns.LengthOrder

/-!
# A Poisson factor preserves likelihood-ratio order

Shift the factor by one to use the kernel
comparison for sequences supported on positive
indices. Coefficients may vanish.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset Conv Length

variable {P K J p k n s r j i a b l d u v m : ℕ} {c : Center} {x y z E L R A B C : ℝ} {f g : Coeffs}

theorem poisson_nn (hx : 0 ≤ x) (i : ℕ) : 0 ≤ poissonTerm x i := by
  unfold poissonTerm
  positivity

theorem poisson_cross (hx : 0 ≤ x) (hi : i ≤ j) (d : ℕ) :
    poissonTerm x i*poissonTerm x (j+d) ≤ poissonTerm x (i+d)*poissonTerm x j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc]
    have he : (↑(i+d):ℝ)+1 ≤ (↑(j+d):ℝ)+1 :=
      by exact_mod_cast (show i+d+1 ≤ j+d+1 by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (↑(i+d):ℝ)+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_left ih hx,
      mul_le_mul_of_nonneg_right he (mul_nonneg (poisson_nn hx i) (poisson_nn hx (j+d+1))),
      congrArg (fun v => v*poissonTerm x i) (poisson_step x (j+d)),
      congrArg (fun v => v*poissonTerm x j) (poisson_step x (i+d))]

def poissonShift (x : ℝ) : Coeffs
  | 0 => 0
  | i+1 => poissonTerm x i

theorem poisson_kernel (hx : 0 ≤ x) : Kernel (poissonShift x) := by
  have hn (i : ℕ) : 0 ≤ poissonShift x i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact poisson_nn hx i
  refine ⟨rfl,hn,?_⟩
  intro i j d hij
  cases i with
  | zero =>
    rw [show poissonShift x 0 = 0 from rfl,zero_mul]
    exact mul_nonneg (hn _) (hn _)
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_add,Nat.succ_add]
      exact poisson_cross hx (by omega : i ≤ j) d

theorem poisson_delay (f : Coeffs) (x : ℝ) (n : ℕ) :
    convolve f (poissonShift x) (n+1) = convolve f (poissonTerm x) n := by
  rw [Length.comm f,Length.comm f]
  simp only [convolve]
  rw [Finset.sum_range_succ']
  simp only [poissonShift,zero_mul,add_zero,Nat.add_sub_add_right,zero_add]

theorem poisson_precedes (hx : 0 ≤ x) (h : Precedes f g) :
    Precedes (convolve f (poissonTerm x)) (convolve g (poissonTerm x)) := by
  intro i j hij
  simpa only [poisson_delay] using
    h.product (poisson_kernel hx) (i+1) (j+1) (by omega)

end Patterns.Weighted.AxisFlow
