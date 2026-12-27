import Patterns.SlopeLoss

/-!
# Binomial expansion of the reversed odd column

Use the same truncation for both parity classes.
The coefficients obey a pair of Pascal identities,
with all terms beyond the degree equal to zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {l i M m r j : ℕ} {x y u : ℝ}

def evenCoeff (l i : ℕ) : ℝ := ((l+i).choose (2*i):ℝ)
def oddCoeff (l i : ℕ) : ℝ := ((l+i+1).choose (2*i+1):ℝ)

theorem odd_coeff_succ (l i : ℕ) : oddCoeff (l+1) i = evenCoeff (l+1) i + oddCoeff l i := by
  rw [oddCoeff,evenCoeff,oddCoeff,Nat.choose_succ_succ',Nat.cast_add,
    show l+1+i=l+i+1 by omega]

theorem even_coeff_succ (l i : ℕ) :
    evenCoeff (l+1) (i+1) = oddCoeff l i + evenCoeff l (i+1) := by
  rw [evenCoeff,oddCoeff,evenCoeff,show l+1+(i+1)=l+i+1+1 by omega,
    show 2*(i+1)=2*i+1+1 by omega,Nat.choose_succ_succ',Nat.cast_add,← Nat.add_assoc l i 1]

theorem inverse_sum (x : ℝ) (l : ℕ) {M : ℕ} (hm : l < M) :
    (∑ i ∈ range M, evenCoeff l i * x^i) = Slope.even x l ∧
    (∑ i ∈ range M, oddCoeff l i * x^i) = Slope.odd x l := by
  induction l with
  | zero =>
    have h₁ : (∑ i ∈ range M, evenCoeff 0 i*x^i) = evenCoeff 0 0*x^0 := by
      apply sum_eq_single_of_mem 0 (mem_range.mpr hm)
      intro i _ hi
      rw [evenCoeff,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    have h₂ : (∑ i ∈ range M, oddCoeff 0 i*x^i) = oddCoeff 0 0*x^0 := by
      apply sum_eq_single_of_mem 0 (mem_range.mpr hm)
      intro i _ hi
      rw [oddCoeff,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
    rw [h₁,h₂]
    norm_num [evenCoeff,oddCoeff,Slope.even,Slope.odd,Slope.rest]
  | succ l ih =>
    obtain ⟨he,ho⟩ := ih (by omega)
    have h : (∑ i ∈ range M, evenCoeff (l+1) i*x^i) = Slope.even x (l+1) := by
      let g (i : ℕ) := evenCoeff (l+1) i*x^i-evenCoeff l i*x^i
      have ht : (∑ i ∈ range (M+1), g i) = ∑ i ∈ range M, g i := by
        rw [sum_range_succ]
        have hh : g M = 0 := by
          rw [show g M = evenCoeff (l+1) M*x^M-evenCoeff l M*x^M from rfl,
            evenCoeff,evenCoeff,Nat.choose_eq_zero_of_lt (by omega : l+1+M < 2*M),
            Nat.choose_eq_zero_of_lt (by omega : l+M < 2*M)]
          simp
        rw [hh,add_zero]
      have h₀ : g 0 = 0 := by simp [g,evenCoeff]
      have h₁ (i : ℕ) : g (i+1) = x*(oddCoeff l i*x^i) := by
        unfold g
        rw [even_coeff_succ,pow_succ]
        ring
      rw [sum_range_succ',h₀,add_zero] at ht
      simp only [h₁,← mul_sum,ho] at ht
      unfold g at ht
      rw [sum_sub_distrib,he] at ht
      rw [Slope.even_step]
      linarith only [ht]
    refine ⟨h,?_⟩
    simp only [odd_coeff_succ,add_mul,sum_add_distrib,h,ho,Slope.odd_step]
    exact add_comm _ _

end Patterns.Weighted.AxisFlow
