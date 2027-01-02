import Patterns.WeightedRows

/-!
# A tangent inequality for two natural exponents

After multiplying by q^m the exponent difference may
be negative. Both directions follow from polynomial
identities with a nonnegative multiple of (q−1)².
-/

noncomputable section
namespace Patterns.Weighted.FixedRate

variable {q : ℝ} {m : ℕ}

theorem tangent_forward (hq : 0 ≤ q) (d : ℕ) :
    1+(d:ℝ)*(q-1) ≤ q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih hq,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (q-1))]

theorem tangent_step (hq : 0 ≤ q) (d : ℕ) :
    q^(d+1)*(1-((d:ℝ)+1)*(q-1)) ≤ q^d*(1-(d:ℝ)*(q-1)) := by
  rw [pow_succ]
  linarith only [show 0 ≤ q^d*((d:ℝ)+1)*(q-1)^2 by positivity]

theorem tangent_backward (hq : 0 ≤ q) (d : ℕ) :
    q^d*(1-(d:ℝ)*(q-1)) ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ]
    exact (tangent_step hq d).trans ih

theorem tangent_strict (hq : 0 ≤ q) (he : q ≠ 1) (hm : 1 ≤ m) :
    q^m*(1-(m:ℝ)*(q-1)) < 1 := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [pow_one,Nat.cast_one]
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr he)]
  | succ m _ ih =>
    rw [Nat.cast_succ]
    exact (tangent_step hq m).trans_lt ih

theorem tangent_compare (hq : 0 ≤ q) (m n : ℕ) :
    q^m*(1+((n:ℝ)-m)*(q-1)) ≤ q^n := by
  rcases le_total m n with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add,add_sub_cancel_left,pow_add]
    exact mul_le_mul_of_nonneg_left (tangent_forward hq d) (by positivity)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add,pow_add]
  calc
    _ = q^n*(q^d*(1-(d:ℝ)*(q-1))) := by ring
    _ ≤ q^n*1 := mul_le_mul_of_nonneg_left (tangent_backward hq d) (by positivity)
    _ = _ := mul_one _

end Patterns.Weighted.FixedRate
