import Patterns.LowRoot

/-!
# Linear growth of the odd loss at large activity

Group consecutive even and odd polynomials. At t ≥ l(l+1) the
even polynomial is at most twice its leading monomial. Sum this
bound through the odd steps to keep the constant polynomial in l.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Switch

variable {t : ℝ} {j l : ℕ}

theorem pair_pol (ht : 0 < t) (hl : (l:ℝ)*(l+1) ≤ t) :
    t * pol t (2*l) ≤ (t + l*(l+1))*t^l ∧
      pol t (2*l+1) ≤ 2*((l:ℝ)+1)*t^l := by
  induction l with
  | zero => norm_num [pol]
  | succ l ih =>
    rw [Nat.cast_succ] at hl
    have hs : (l:ℝ)*(l+1) ≤ t := by
      linarith only [hl,Nat.cast_nonneg (α:=ℝ) l]
    obtain ⟨he,ho⟩ := ih hs
    have h₁ : t * pol t (2*l+2) ≤ (t+((l:ℝ)+1)*(l+1+1))*t^(l+1) := by
      rw [pol,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left he ht.le, mul_le_mul_of_nonneg_left ho ht.le]
    have h₂ : pol t (2*l+2) ≤ 2*t^(l+1) := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [h₁,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ t^(l+1))]
    rw [Nat.mul_succ,Nat.cast_succ]
    refine ⟨h₁,?_⟩
    rw [show 2*l+2+1 = 2*l+1+2 by omega,pol]
    rw [pow_succ] at h₂ ⊢
    linarith only [h₂,mul_le_mul_of_nonneg_left ho ht.le]

def start (j : ℕ) := j/2*(j/2+1)

theorem odd_pol (ht : 0 < t) (ho : j%2 = 1) (h : (start j:ℝ) ≤ t) :
    pol t j ≤ ((j:ℝ)+1)*t^(j/2) := by
  have hs : ((j/2:ℕ):ℝ)*(((j/2:ℕ):ℝ)+1) ≤ t := by
    unfold start at h
    push_cast at h
    exact h
  have hh := (pair_pol ht hs).2
  rw [show 2*(j/2)+1 = j by omega] at hh
  have he : (j:ℝ) = 2*↑(j/2:ℕ)+1 := by exact_mod_cast (by omega : j = 2*(j/2)+1)
  linarith only [hh,congrArg (fun x : ℝ => x*t^(j/2)) he]

theorem odd_loss (ht : 0 < t) (ho : j%2 = 1) (h : (start j:ℝ) ≤ t) :
    t/((j:ℝ)+1)^2 ≤ loss j t := by
  rw [loss,div_le_div_iff₀ (by positivity) (sq_pos_of_pos (pol_pos ht.le j))]
  have hh := pow_le_pow_left₀ (pol_pos ht.le j).le (odd_pol ht ho h) 2
  refine (mul_le_mul_of_nonneg_left hh ht.le).trans_eq ?_
  rw [mul_pow,← pow_mul]
  have he : t^j = t^(j/2*2)*t := by
    rw [← pow_succ,show j/2*2+1 = j by omega]
  rw [he]
  ring

end Patterns.Weighted.Uniform
