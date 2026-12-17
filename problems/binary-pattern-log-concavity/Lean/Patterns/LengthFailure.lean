import Patterns.LengthExcess
import Mathlib.Data.Nat.Choose.Cast

/-! Every larger integer slope fails, already for the indicator
of a finite interval starting at one. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def capped (p : ℕ) (i : ℕ) : ℝ := if 1 ≤ i ∧ i ≤ p then 1 else 0

theorem capped_kernel (p : ℕ) : Kernel (capped p) := by
  refine ⟨by simp [capped],fun i => by unfold capped; split <;> norm_num,?_⟩
  intro i j d hij
  unfold capped
  split_ifs <;> first | norm_num1; done | omega

theorem capped_pair {n p : ℕ} (h : p < n) :
    parts (capped p) 2 n = ((p+1-(n-p):ℕ):ℝ) := by
  rw [parts_two]
  have he : (capped p ⊛ capped p) n = ∑ _ ∈ Icc (n-p) p, (1:ℝ) := by
    have hs : Icc (n-p) p ⊆ range (n+1) := by
      intro i hi
      simp only [mem_Icc,mem_range] at hi ⊢
      omega
    unfold convolve
    rw [← sum_subset hs (by
      intro i hi hj
      simp only [mem_Icc,mem_range] at hi hj
      unfold capped
      split_ifs <;> first | norm_num1; done | omega)]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [capped,capped,if_pos (by omega),if_pos (by omega),one_mul]
  simp [he,Nat.card_Icc]

private theorem thirds {d : ℕ} (hd : 2 ≤ d) :
    parts (capped (d+1)) 3 (3*d+1) = 6 := by
  have hs : ({d-1,d,d+1} : Finset ℕ) ⊆ range (3*d+1+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton,mem_range] at hi ⊢
    omega
  rw [parts,convolve]
  rw [← sum_subset hs (by
    intro i hi hj
    simp only [mem_insert,mem_singleton,mem_range] at hi hj
    by_cases ht : 1 ≤ i ∧ i ≤ d+1
    · rw [capped_pair (by omega : d+1 < 3*d+1-i),
        Nat.sub_eq_zero_of_le (by omega : d+1+1 ≤ 3*d+1-i-(d+1)),Nat.cast_zero,mul_zero]
    · rw [capped,if_neg ht,zero_mul])]
  have hx (i : ℕ) (ha : d-1 ≤ i) (hb : i ≤ d+1) :
      capped (d+1) i * parts (capped (d+1)) 2 (3*d+1-i) = ((i+2-d:ℕ):ℝ) := by
    rw [capped,if_pos (by omega),capped_pair (by omega : d+1 < 3*d+1-i),
      one_mul,show d+1+1-(3*d+1-i-(d+1))=i+2-d by omega]
  rw [sum_insert (by simp; omega),sum_insert (by simp),sum_singleton,
    hx _ (by omega) (by omega),hx _ (by omega) (by omega),hx _ (by omega) (by omega),
    show d-1+2-d=1 by omega,show d+2-d=2 by omega,show d+1+2-d=3 by omega]
  norm_num

theorem rising_failure (d : ℕ) (hd : 2 ≤ d) :
    normalized (capped (d+1)) (d+1+d) 2^2 <
      normalized (capped (d+1)) (d+1) 1 * normalized (capped (d+1)) (d+1+d+d) 3 := by
  unfold normalized
  rw [parts_one,capped,if_pos (by omega),capped_pair (by omega : d+1 < d+1+d),
    show d+1+1-(d+1+d-(d+1))=2 by omega,
    show d+1+d+d=3*d+1 by omega,thirds hd,
    show d+1+d-1=2*d by omega,show 3*d+1-1=3*d by omega,
    show 2-1=1 by rfl,show 3-1=2 by rfl,Nat.choose_one_right,Nat.cast_choose_two]
  norm_num
  have hz : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have ht : 0 < (d:ℝ)*3-1 := by linarith
  field_simp
  nlinarith

end Patterns.Length
