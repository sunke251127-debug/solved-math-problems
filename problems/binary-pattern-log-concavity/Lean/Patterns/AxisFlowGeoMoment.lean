import Patterns.AxisFlowTiltRows
import Patterns.DensityDerivative

/-!
# Differentiating finite moments of the consumed length

The unnormalised moments are linear in the tiling
weights. Multiplication by the argument after each
derivative simply raises the moment order by one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Finset

variable {Z : ℝ} {m : Model Z} {p i j s a n k : ℕ} {q t d u v x y z l w M : ℝ} {F G E H V W : ℝ → ℝ}

def momentTerm (k a : ℕ) (q : ℝ) := (a:ℝ)^k*q^a

def momentAt (C : OffsetSum) (k : ℕ) (q : ℝ) := C (fun a => momentTerm k a q)

theorem moment_zero (C : OffsetSum) (q : ℝ) : momentAt C 0 q = C (geometric q) := by
  simp [momentAt,momentTerm]
  rfl

theorem point_derivative (hq : 0 < q) (k a : ℕ) :
    HasDerivAt (momentTerm k a) (momentTerm (k+1) a q/q) q := by
  cases a with
  | zero =>
    unfold momentTerm
    simp only [Nat.cast_zero,pow_zero,zero_pow (Nat.succ_ne_zero k),mul_one,zero_div]
    exact hasDerivAt_const q ((0:ℝ)^k)
  | succ a =>
    have h : momentTerm (k+1) a.succ q/q =
        ((a.succ:ℕ):ℝ)^k*(((a.succ:ℕ):ℝ)*q^a.succ/q) := by
      rw [momentTerm,pow_succ _ k]
      ring
    rw [h]
    exact (pow_deriv (Nat.succ_pos a) hq).const_mul (((a.succ:ℕ):ℝ)^k)

def Differentiates (C : OffsetSum) (q : ℝ) :=
  ∀ k, HasDerivAt (momentAt C k) (momentAt C (k+1) q/q) q

theorem Differentiates.point (hq : 0 < q) (a : ℕ) : Differentiates (pointMass a) q :=
  fun k => point_derivative hq k a

theorem Differentiates.mix {C D : OffsetSum}
    (h : Differentiates C q) (h' : Differentiates D q) (z : ℝ) :
    Differentiates (C+z • D) q := by
  intro k
  have he (r : ℕ) : momentAt (C+z • D) r = fun x => momentAt C r x+z*momentAt D r x := by
    funext x
    rw [momentAt,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] <;> rfl
  rw [he,he]
  convert (h k).add ((h' k).const_mul z) using 1
  ring

theorem Differentiates.sum {C : ℕ → OffsetSum} (h : ∀ j, Differentiates (C j) q)
    (p : ℕ) : Differentiates (∑ j ∈ range p, C j) q := by
  intro k
  have he (r : ℕ) : momentAt (∑ j ∈ range p, C j) r = fun x =>
      ∑ j ∈ range p, momentAt (C j) r x := by
    funext x
    simp only [momentAt,LinearMap.sum_apply]
  rw [he,he]
  have ht := HasDerivAt.fun_sum (u:=range p) (A:=fun j => momentAt (C j) k)
    (A':=fun j => momentAt (C j) (k+1) q/q) (fun j _ => h j k)
  simpa only [div_eq_mul_inv,← sum_mul] using ht

theorem cost_derivative (hq : 0 < q) (m : Model Z) (p i a : ℕ) :
    Differentiates (costSum m p i a) q := by
  induction i using Nat.twoStepInduction generalizing a with
  | zero => exact Differentiates.point hq _
  | one =>
    rw [costSum]
    exact Differentiates.mix (Differentiates.sum (fun _ => Differentiates.point hq _) p)
      (Differentiates.point hq _) _
  | more i ih ih' =>
    rw [costSum]
    exact Differentiates.mix (Differentiates.sum (fun _ => ih' _) p) (ih _) _

end Patterns.Weighted.AxisFlow
