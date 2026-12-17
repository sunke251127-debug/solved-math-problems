import Patterns.PathWords
import Mathlib.Data.Nat.Choose.Cast

/-! Exact first-column obstruction for 10 with 100 or 110. -/

noncomputable section
namespace Patterns.Weighted.Family
open EdgePath.Law

/-- The ordinary first log-concavity determinant. -/
def firstMinor (w : Family) (n : ℕ) : ℝ :=
  w.words n 1 ^ 2 - w.words n 0 * w.words n 2

/-- At length n ≥ 4 the sign changes at this weight. -/
def criticalWeight (n : ℕ) : ℝ :=
  1/2 + 3*((n:ℝ)^2-2*n-1)/((n:ℝ)*(n-1)*(n-3))

variable (w : Family)

theorem weighted_three_first_counts (hp : w.a+w.b=1)
    (hb : w.base=true) (hs : w.start=true) (n : ℕ) (hn : 1 ≤ n) :
    w.words n 0 = n ∧ w.words n 1 = ((n-1).choose 2:ℝ) ∧
    w.words n 2 = ((n-2).choose 3:ℝ) + w.z*((n-1).choose 3:ℝ) := by
  have hd : w.model.degreeShift = 1 := by simp [model,hb,hs]
  have hi (k : ℕ) : w.index k = k := by simp [index, model, offset, hb, hs]
  have hc : w.pathLaw.c = w.z := by simp [pathLaw,offset,hb,hs]
  rw [w.weighted_path_count hp n 0 hn (Or.inl (by omega)),
    w.weighted_path_count hp n 1 hn (Or.inl (by omega)),
    w.weighted_path_count hp n 2 hn (Or.inl (by omega))]
  norm_num [hi,hd,EdgePath.Law.entry,value_zero,value_one,value_two,test,hc]

private theorem cast_choose_three (a : ℕ) (ha : 2 ≤ a) :
    (a.choose 3:ℝ) = (a:ℝ)*(a-1)*(a-2)/6 := by
  have hh : (a.choose 3:ℝ)*3=(a.choose 2:ℝ)*((a-2:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq a 2
  rw [Nat.cast_sub ha, Nat.cast_choose_two] at hh
  push_cast at hh
  linarith

theorem weighted_three_first_minor (hp : w.a+w.b=1) (hb : w.base=true)
    (hs : w.start=true) (n : ℕ) (hn : 4 ≤ n) :
    w.firstMinor n = (n:ℝ)*(n-1)*(n-2)*(n-3)/6*(criticalWeight n-w.z) := by
  have hr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ) ≠ 0 := by linarith
  have h₂ : (n:ℝ)-1 ≠ 0 := by linarith
  have h₃ : (n:ℝ)-3 ≠ 0 := by linarith
  obtain ⟨h0,h1,h2⟩ := w.weighted_three_first_counts hp hb hs n (by omega)
  rw [firstMinor,h0,h1,h2,Nat.cast_choose_two,cast_choose_three _ (by omega),
    cast_choose_three _ (by omega),Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n), criticalWeight]
  push_cast
  field_simp
  ring

theorem weighted_three_first_sign (hp : w.a+w.b=1) (hb : w.base=true)
    (hs : w.start=true) (n : ℕ) (hn : 4 ≤ n) :
    (0 < w.firstMinor n ↔ w.z < criticalWeight n) ∧
    (w.firstMinor n = 0 ↔ w.z = criticalWeight n) ∧
    (w.firstMinor n < 0 ↔ criticalWeight n < w.z) := by
  have hr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (n:ℝ)*(n-1)*(n-2)*(n-3)/6 :=
    div_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)) (by norm_num)
  rw [w.weighted_three_first_minor hp hb hs n hn]
  refine ⟨by rw [mul_pos_iff_of_pos_left hc, sub_pos], ?_, ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm]
  · constructor
    · intro h
      by_contra! he
      exact h.not_ge (mul_nonneg hc.le (sub_nonneg.mpr he))
    · exact fun h => mul_neg_of_pos_of_neg hc (sub_neg.mpr h)

end Patterns.Weighted.Family
