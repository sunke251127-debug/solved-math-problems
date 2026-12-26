import Patterns.LongPatternBinomial
import Mathlib.Algebra.BigOperators.Intervals

/-!
# One unsplit step of the normalized avoidance recursion

A step pays a cost in {1,...,p}. A boundary weight e permits cost
zero as well. Coefficients on either side of the order comparison
may have either sign, so it also applies to short words.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Finset

def step (p : ℕ) (e : ℝ) (f : ℕ → ℝ) (a : ℕ) :=
  ((∑ i ∈ range p, f (a+i+1)) + e * f a) / ((p:ℝ)+e)

variable {p a b : ℕ} {e A B : ℝ} {f g : ℕ → ℝ}

theorem step_le (he : 0 ≤ e)
    (h : ∀ i ≤ p, A * f (a+i) ≤ B * g (b+i)) :
    A * step p e f a ≤ B * step p e g b := by
  unfold step
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_add,mul_add B,Finset.mul_sum,Finset.mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    simpa only [← Nat.add_assoc] using h (i+1) (mem_range.mp hi)
  have hh := mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le _)) he
  simp only [Nat.add_zero] at hh
  linarith only [hh]

theorem step_const (hp : 1 ≤ p) (he : 0 ≤ e) (y : ℝ) (a : ℕ) :
    step p e (fun _ => y) a = y := by
  have hh : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold step
  simp only [sum_const,card_range,nsmul_eq_mul]
  rw [div_eq_iff (by positivity)]
  ring

theorem step_nonnegative (p : ℕ) (he : 0 ≤ e) (h : ∀ x, 0 ≤ f x) (a : ℕ) :
    0 ≤ step p e f a := by
  unfold step
  exact div_nonneg (add_nonneg (sum_nonneg fun _ _ => h _) (mul_nonneg he (h _)))
    (by positivity)

theorem step_anti (p : ℕ) (he : 0 ≤ e) (h : Antitone f) : Antitone (step p e f) := by
  intro a b hab
  simpa using (step_le (A:=1) (B:=1) (f:=f) (g:=f) (a:=b) (b:=a) (p:=p) he
    fun i _ => by simpa using h (Nat.add_le_add_right hab i))

theorem step_lower (hp : 1 ≤ p) (he : 0 ≤ e) (y : ℝ)
    (h : ∀ i ≤ p, A*y ≤ B*f (a+i)) : A*y ≤ B*step p e f a := by
  have hh := step_le (f:=fun _ => y) (a:=a) he h
  rwa [step_const hp he] at hh

theorem step_upper (hp : 1 ≤ p) (he : 0 ≤ e) (y : ℝ)
    (h : ∀ i ≤ p, A*f (a+i) ≤ B*y) : A*step p e f a ≤ B*y := by
  have hh := step_le (g:=fun _ => y) (b:=a) he h
  rwa [step_const hp he] at hh

end Patterns.Weighted.LongPattern
