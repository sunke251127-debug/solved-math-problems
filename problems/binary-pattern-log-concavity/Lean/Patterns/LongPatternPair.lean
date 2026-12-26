import Patterns.LongPatternMean

/-!
# Replacing a dimer by two single cells

The dimer pays p. At least p(p-1)/2 ordered pairs of positive
single costs pay at most p. This yields a relative comparison
even if the binomial vanishes at some of the other costs.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern
open Finset

variable {p : ℕ} {e : ℝ} {f : ℕ → ℝ}

theorem lower_triangle (h : Antitone f) (hf : ∀ a, 0 ≤ f a) (p a i : ℕ) :
    ((p-1-i:ℕ):ℝ) * f (a+p) ≤ ∑ j ∈ range p, f (a+i+1+j+1) := by
  have hs : p-1-i ≤ p := by omega
  calc
    _ = ∑ _j ∈ range (p-1-i), f (a+p) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ j ∈ range (p-1-i), f (a+i+1+j+1) := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      exact h (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun _ _ _ => hf _)

theorem triangle_mass (hp : 1 ≤ p) :
    (∑ i ∈ range p, ((p-1-i:ℕ):ℝ)) * 2 = (p:ℝ) * ((p:ℝ)-1) := by
  rw [sum_range_reflect (fun i => (i:ℝ)) p,← Nat.cast_sum]
  have hh : ((∑ i ∈ range p, i : ℕ):ℝ) * 2 = (p:ℝ) * ((p-1:ℕ):ℝ) := by
    exact_mod_cast sum_range_id_mul_two p
  rwa [Nat.cast_sub hp,Nat.cast_one] at hh

theorem pair_bound (hp : 5 ≤ p) (he : 0 ≤ e) (he' : e ≤ 1)
    (h : Antitone f) (hf : ∀ a, 0 ≤ f a) (a : ℕ) :
    f (a+p) ≤ 3 * step p 0 (step p e f) a := by
  have hp' : 1 ≤ p := by omega
  have hr : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hh (i : ℕ) : ((p-1-i:ℕ):ℝ) * f (a+p) ≤
      ((p:ℝ)+e) * step p e f (a+i+1) := by
    unfold step
    rw [mul_div_cancel₀ _ (show (p:ℝ)+e ≠ 0 by linarith)]
    exact (lower_triangle h hf p a i).trans (le_add_of_nonneg_right (mul_nonneg he (hf _)))
  have ht := sum_le_sum (s:=range p) (fun i _ => hh i)
  rw [← sum_mul,← mul_sum] at ht
  have hg : (p:ℝ)+e ≤ 3*((p:ℝ)-1)/2 := by linarith
  have hh' : (p:ℝ)*((p:ℝ)+e) ≤ 3 * ∑ i ∈ range p, ((p-1-i:ℕ):ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) p),triangle_mass hp']
  rw [step,zero_mul,add_zero,add_zero]
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : (0:ℝ) < p)]
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)+e by linarith)
  linarith only [ht,mul_le_mul_of_nonneg_right hh' (hf (a+p))]

end Patterns.Weighted.LongPattern
