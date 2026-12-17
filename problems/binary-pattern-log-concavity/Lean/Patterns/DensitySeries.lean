import Patterns.DensityCalculus
import Patterns.WeightedBridge
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact length generating functions for the binomial rows. -/

noncomputable section
namespace Patterns.Density
open Weighted

def initial (s a : ℕ) (x : ℝ) : ℝ := x^a * geom x ^ s / (1-x)

theorem shifted_series (s a : ℕ) {x : ℝ} (hx : 0 < x) (h : x < 1) :
    HasSum (fun n => shifted n s a * x^n) (initial s a x) := by
  rw [← hasSum_nat_add_iff' (a+s)]
  have hz : ∑ i ∈ Finset.range (a+s), shifted i s a * x^i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases ht : a ≤ i
    · simp [shifted,ht,Nat.choose_eq_zero_of_lt (show i-a < s by omega)]
    · simp [shifted,ht]
  rw [hz, sub_zero]
  have hn : ‖x‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hx] using h
  have ht := (hasSum_choose_mul_geometric_of_norm_lt_one s hn).mul_left (x^(a+s))
  have he : initial s a x = x^(a+s) * (1/(1-x)^(s+1)) := by
    unfold initial geom
    rw [pow_add,pow_succ (1-x),div_pow]
    have hd := sub_pos.mpr h
    field_simp
  rw [he]
  apply ht.congr_fun
  intro i
  rw [shifted, if_pos (by omega), show i+(a+s)-a = i+s by omega, pow_add x i]
  ring

def poly (p : ℕ) (x z b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => words p x + b
  | j+2 => words p x * poly p x z b (j+1) + z * x^p * poly p x z b j

private lemma shift_sum (p s a : ℕ) {x : ℝ} (h : x < 1) (c : ℝ) :
    (∑ i ∈ Finset.range p, initial s (a+i+1) x * c) =
      initial s a x * (words p x*c) := by
  have he (i : ℕ) : initial s (a+i+1) x*c = x^i * (x*initial s a x*c) := by
    unfold initial
    rw [pow_succ,pow_add]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, geom_sum_eq h.ne]
  unfold words
  rw [show x-1 = -(1-x) by ring, div_neg]
  ring

variable {Z : ℝ} (m : Model Z)

theorem row_series (p s r a : ℕ) {x : ℝ} (hx : 0 < x) (h : x < 1) :
    HasSum (fun n => row m p s n r a * x^n)
      (initial s a x * poly p x m.z m.boundary r) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    have step (j : ℕ) (hj : j < r) :
        HasSum (fun n => (∑ i ∈ Finset.range p, row m p s n j (a+i+1)) * x^n)
          (initial s a x * (words p x*poly p x m.z m.boundary j)) := by
      rw [← shift_sum p s a h]
      simp_rw [Finset.sum_mul]
      exact hasSum_sum fun i _ => ih j hj (a+i+1)
    match r with
    | 0 => simpa [row,poly] using shifted_series s a hx h
    | 1 =>
      have ht := (step 0 (by decide)).add ((shifted_series s a hx h).mul_left m.boundary)
      simp only [poly, mul_one,row] at ht
      simp only [row,poly]
      rw [mul_add, mul_comm (initial s a x) m.boundary]
      apply ht.congr_fun
      intro n
      ring
    | j+2 =>
      have ht := (step (j+1) (by omega)).add ((ih j (by omega) (a+p)).mul_left m.z)
      have he : initial s (a+p) x = initial s a x * x^p := by
        unfold initial
        rw [pow_add]
        ring
      rw [he, show m.z * (initial s a x*x^p*poly p x m.z m.boundary j) =
          initial s a x * (m.z*x^p*poly p x m.z m.boundary j) by ring, ← mul_add] at ht
      simp only [row,poly]
      apply ht.congr_fun
      intro n
      ring

end Patterns.Density
