import Patterns.FourValues
import Patterns.PathBin

/-! The two-step determinant inequality for any nonnegative
log-concave test. It retains the complete left boundary term. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

namespace Law
variable (w : Law)

open EdgePath.Law

def defect (r : ℕ) (f : ℕ → ℝ) := w.value (r+1) f^2-w.value r f*w.value (r+2) f

def start (f : ℕ → ℝ) := w.e.toNat * w.value 1 f - w.z*f 2

variable {f : ℕ → ℝ}

theorem ordered_up (hf : Ordered f) (k : ℕ) : Ordered (up f k) := by
  intro i j h
  simp only [up,show j+1+k=j+k+1 by omega,show i+1+k=i+k+1 by omega]
  exact hf _ _ (by omega)

private theorem tests (hf : Ordered f) (r : ℕ) :
    w.value r f*w.value (r+1) (up f 1) ≤ w.value r (up f 1)*w.value (r+1) f ∧
    w.value r f*w.value (r+1) (up f 2) ≤ w.value r (up f 2)*w.value (r+1) f ∧
    w.value r (up f 1)*w.value (r+1) (up f 2) ≤
      w.value r (up f 2)*w.value (r+1) (up f 1) := by
  refine ⟨w.value_minor r _ _ hf,w.value_minor r _ _ ?_,w.value_minor r _ _ ?_⟩
  · intro i j h
    unfold up
    rcases h.eq_or_lt with rfl|hh
    · exact le_of_eq (mul_comm _ _)
    exact (hf i (j+1) (by omega)).trans (hf (i+1) j hh)
  · intro i j h
    exact hf (i+1) (j+1) (by omega)

theorem defect_step (hf : Ordered f) (r : ℕ) :
    w.z^2*w.defect r (up f 2) ≤ w.defect (r+2) f := by
  have h₁ := (w.tests hf (r+2)).1
  have h₂ := (w.tests hf (r+2)).2.1
  have h₃ := mul_le_mul_of_nonneg_left (w.tests hf (r+1)).2.2 w.hz
  unfold defect
  rw [w.value_step (r+2) f,w.value_step (r+1) f,w.value_step r f]
  rw [w.value_step (r+1) f,w.value_step r f] at h₁ h₂
  linarith only [h₁,h₂,h₃]

theorem defect_zero (hf : Ordered f) : f 0*w.start f ≤ w.defect 0 f := by
  have h₁ := (w.tests hf 0).1
  have h₂ := (w.tests hf 0).2.1
  simp only [value_zero,up,Nat.zero_add] at h₁ h₂
  unfold defect start
  rw [w.value_step 0]
  simp only [value_zero,up,Nat.zero_add]
  linarith only [h₁,h₂,congrArg (fun x => w.value 1 f*x) (w.value_one f)]

theorem defect_one (hf : Ordered f) : -w.z*f 2*w.start f ≤ w.defect 1 f := by
  have h₁ := (w.tests hf 1).1
  have h₂ := (w.tests hf 1).2.1
  have h₃ := (w.tests hf 0).2.2
  have h₄ := (w.tests hf 0).2.1
  unfold defect start
  rw [w.value_step 1,w.value_step 0]
  rw [w.value_step 0 f] at h₁ h₂
  simp only [value_zero,up,Nat.zero_add] at h₁ h₂ h₃ h₄ ⊢
  have he := congrArg (fun x => w.z*w.value 1 (up f 2)*x) (w.value_one f)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ w.hz,
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg w.hz (Nat.cast_nonneg w.e.toNat)),he]

end Law

end Patterns.Four
