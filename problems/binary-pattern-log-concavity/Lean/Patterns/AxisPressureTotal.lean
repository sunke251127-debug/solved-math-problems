import Patterns.AxisPressureSums

/-!
# An exact positive recurrence for the tilted word count

Summing first over the score expresses one length in terms
of p previous lengths and one auxiliary value.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

open Finset

variable {Z : ℝ} (m : Model Z) {p n k : ℕ} {x t : ℝ}

theorem terms (p : ℕ) (t : ℝ) {N : ℕ} (h : n ≤ N) :
    total m p t n = (∑ k ∈ range N, mainRow m p n (k+1)*t^(k+1)) + 1 := by
  rw [← total_pad m p t h,sum_range_succ',zero_score,pow_zero,one_mul]

theorem moved (p n : ℕ) (t : ℝ) :
    (∑ k ∈ range (n+1), (∑ i ∈ range p, mainRow m p (n-(i+1)) k) * t^k) =
      ∑ i ∈ range p, total m p t (n-(i+1)) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => total_pad m p t (Nat.sub_le n (i+1))

theorem total_next (h : p ≤ n) (t : ℝ) :
    total m p t (n+1) = total m p t n +
      t * ((∑ i ∈ range p, total m p t (n-(i+1))) + m.z * (t * extra m p t (n-p))) := by
  rw [terms m p t (n:=n+1) le_rfl,terms m p t (Nat.le_succ n),
    ← moved m p n t,← earlier_sum m p n t,add_right_comm _ 1,
    mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [renewal m h,pow_succ]
  ring

end Patterns.Weighted.AxisPressure
