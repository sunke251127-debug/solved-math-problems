import Patterns.DimerSignOutside
import Patterns.DimerSignSupport

/-!
# The last two possible tiling terms

For even length the highest index uses only dimers. One
fewer dimer leaves a choice of two single-step positions.
The formulas include half length zero.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {n l t : ℤ}

theorem bin_symm (n i : ℤ) : bin n i = bin n (n-i) := by
  by_cases h : 0 ≤ i ∧ i ≤ n
  · rw [bin,bin,if_pos h,if_pos (by omega),
      show (n-i).toNat=n.toNat-i.toNat by omega,Nat.choose_symm (by omega)]
  rw [bin_out (by omega : i < 0 ∨ n < i),bin_out (by omega : n-i < 0 ∨ n < n-i)]

theorem bin_two (hn : 0 ≤ n) : bin n 2 = (n:ℝ)*(n-1)/2 := by
  have he := horizontal n 1
  rw [bin_one hn,Int.cast_one,show (1:ℤ)+1=2 by decide] at he
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  linarith

theorem last_even (hl : 0 ≤ l) : W (2*l) l = 1 := by
  rw [W,show 2*l-l=l by omega,bin_symm,sub_self]
  simp [bin,hl]

theorem last_odd (hl : 0 ≤ l) : W (2*l+1) l = (l:ℝ)+1 := by
  rw [W,show 2*l+1-l=l+1 by omega,bin_symm,show l+1-l=1 by omega,
    bin_one (by omega),Int.cast_add,Int.cast_one]

theorem previous_even (hl : 0 ≤ l) :
    W (2*l) (l-1) = (l:ℝ)*(l+1)/2 := by
  rw [W,show 2*l-(l-1)=l+1 by omega,bin_symm,show l+1-(l-1)=2 by omega,
    bin_two (by omega),Int.cast_add,Int.cast_one]
  ring

theorem before_even (hl : 1 ≤ l) : W (2*l-1) (l-1) = (l:ℝ) := by
  rw [show 2*l-1=2*(l-1)+1 by omega,last_odd (by omega),Int.cast_sub,Int.cast_one,sub_add_cancel]

theorem last_pair {f g : ℤ → ℝ} {i j : ℤ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (ht : t=i+j)
    (hf : ∀ k, f k ≠ 0 → k ≤ i) (hg : ∀ k, g k ≠ 0 → k ≤ j) :
    convolve t f g = f i * g j := by
  unfold convolve
  rw [sum_eq_single_of_mem i (mem_Icc.mpr ⟨hi,by omega⟩)]
  · rw [show t-i=j by omega]
  intro k _ hk
  by_cases hu : f k = 0
  · rw [hu,zero_mul]
  have := hf k hu
  have hv : g (t-k) = 0 := by
    by_contra hn
    have := hg _ hn
    omega
  rw [hv,mul_zero]

end Patterns.Weighted.DimerSign
