import Patterns.HermiteMixed

/-! Comparison with a finite list of even coefficients. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

def positiveTail (p : ℝ[X]) : Prop := ∀ i, 0 ≤ p.coeff (i+1)

theorem eval_lower {p : ℝ[X]} (h : positiveTail p) (d : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ i ∈ Finset.range (d+1), p.coeff (2*i) * a^(2*i)) ≤ p.eval a := by
  rw [eval_eq_sum_range' (show p.natDegree < p.natDegree+2*d+1 by omega)]
  let s := (Finset.range (d+1)).image (fun i => 2*i)
  have hs : s ⊆ Finset.range (p.natDegree+2*d+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range] at *
    omega
  have hz : 0 ∈ s := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i => p.coeff i * a^i) hs (by
      intro i _ hi
      cases i with
      | zero => exact (hi hz).elim
      | succ i => exact mul_nonneg (h i) (pow_nonneg ha _))
  unfold s at he
  rw [Finset.sum_image (by intro i _ j _ hij; dsimp at hij; omega)] at he
  exact he

theorem eval_mono {p : ℝ[X]} (h : positiveTail p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  cases i with
  | zero => simp
  | succ i => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (h i)

theorem eval_strict {p : ℝ[X]} (h : positiveTail p) (h₂ : 0 < p.coeff 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    p.eval a < p.eval b := by
  have hl : p.natDegree < p.natDegree+3 := by omega
  rw [eval_eq_sum_range' hl,eval_eq_sum_range' hl]
  apply Finset.sum_lt_sum
  · intro i _
    cases i with
    | zero => simp
    | succ i => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (h i)
  · exact ⟨2,Finset.mem_range.mpr (by omega),
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha (by decide)) h₂⟩

theorem origin_pos {p : ℝ[X]} (h : positiveTail p) (h₀ : 0 < p.coeff 0)
    {a : ℝ} (ha : 0 ≤ a) : 0 < p.eval a := by
  have ht := eval_lower h 0 ha
  simpa using lt_of_lt_of_le (show 0 <
    ∑ i ∈ Finset.range (0+1), p.coeff (2*i)*a^(2*i) by simpa using h₀) ht

end Patterns.Hermite
