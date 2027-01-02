import Patterns.DimerSignEvaluate

/-!
# Reversing a polynomial at a fixed cutoff

The cutoff can exceed the actual degree. Evaluating the
reversed polynomial at zero returns the prescribed last
coefficient even if it vanishes.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {n a : ℕ} {f : ℤ → ℝ} {x y z : ℝ}

def reverseAt (n : ℕ) (f : ℤ → ℝ) (x : ℝ) :=
  ∑ i ∈ range (n+1), f i * x^(n-i)

theorem reverse_split (n : ℕ) (f : ℤ → ℝ) (x : ℝ) :
    reverseAt n f x = (∑ i ∈ range n, f i * x^(n-i)) + f n := by
  rw [reverseAt,sum_range_succ,Nat.sub_self,pow_zero,mul_one]

theorem reverse_zero (n : ℕ) (f : ℤ → ℝ) : reverseAt n f 0 = f n := by
  rw [reverse_split,sum_eq_zero,zero_add]
  intro i hi
  have := mem_range.mp hi
  rw [zero_pow (by omega : n-i ≠ 0),mul_zero]

theorem reverse_eval (n : ℕ) (f : ℤ → ℝ) (hz : 0 < z) :
    evaluate n f z = z^n * reverseAt n f z⁻¹ := by
  unfold evaluate reverseAt
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht : z^n * (z⁻¹)^(n-i) = z^i := by
    rw [inv_pow,← div_eq_mul_inv,div_eq_iff (pow_pos hz _).ne',← pow_add,
      Nat.add_sub_of_le h]
  rw [mul_left_comm,ht]

theorem reverse_le (hf : ∀ i : ℕ, i < n → 0 ≤ f i) (hx : 0 ≤ x) (hxy : x ≤ y) :
    reverseAt n f x ≤ reverseAt n f y := by
  rw [reverse_split,reverse_split n f y]
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (hf i (mem_range.mp hi))

theorem reverse_lt (hf : ∀ i : ℕ, i < n → 0 ≤ f i) (ha : a+1=n) (hp : 0 < f a)
    (hx : 0 ≤ x) (hxy : x < y) : reverseAt n f x < reverseAt n f y := by
  rw [reverse_split,reverse_split n f y]
  refine add_lt_add_of_lt_of_le ?_ le_rfl
  apply sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (hf i (mem_range.mp hi))
  refine ⟨a,mem_range.mpr (by omega),?_⟩
  rw [show n-a=1 by omega,pow_one,pow_one]
  exact mul_lt_mul_of_pos_left hxy hp

theorem reverse_lower (hf : ∀ i : ℕ, i < n → 0 ≤ f i) (ha : a+1=n)
    (hx : 0 ≤ x) : f a * x + f n ≤ reverseAt n f x := by
  rw [reverse_split]
  refine add_le_add ?_ le_rfl
  have hh := single_le_sum (s:=range n) (f:=fun i : ℕ => f i * x^(n-i))
    (fun i hi => mul_nonneg (hf i (mem_range.mp hi)) (pow_nonneg hx _))
    (mem_range.mpr (by omega : a < n))
  simpa only [show n-a=1 by omega,pow_one] using hh

end Patterns.Weighted.DimerSign
