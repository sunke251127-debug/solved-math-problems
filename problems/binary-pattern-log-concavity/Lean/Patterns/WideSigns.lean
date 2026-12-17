import Patterns.WideCases

/-! Activity tests on all fixed-column limits. A negative result implies a
strict reversal in one of the first four columns of every sufficiently long row. -/

noncomputable section
namespace Patterns.Weighted.Family
open Filter
variable {Z : ℝ} (w : Family Z)

/-- A sign test. This number need not be the minimum limit. -/
def initialTest : ℝ :=
  let p := w.model.p
  if w.base=w.start then p^2-(1+(w.model.degreeShift:ℝ))*w.z
  else if w.base then thirdTest p w.z 2
  else min ((p+1)*(p+2)-w.z) (thirdTest p w.z 3)

theorem initial_sign (strict : Bool) :
    passes strict (w.fourBest true 1) ↔ passes strict w.initialTest := by
  have hz (k : ℕ) : column w.model (w.correction true) k = gamma w.model k := by
    simp [column, scale, correction, div_self (show (k:ℝ)+1≠0 by positivity)]
  by_cases he : w.base=w.start
  · rw [w.four_eq_first true 1 le_rfl (.inr (.inr he))]
    simp only [best,cutoff,hz,passes_min,initialTest,if_pos he]
    exact equal_start_gate _ _ (by simp [model,he]) (by cases h : w.start <;> simp [model,he,h])
  have hb : w.model.boundary = 1 := by simp [model,he]
  have hd : w.model.degreeShift = 0 := by
    cases hx : w.base <;> cases hy : w.start <;> simp [hx,hy,model] at he ⊢
  simp only [fourBest,best,cutoff,hz,passes_min,initialTest,if_neg he,Nat.reduceAdd]
  split
  · next h =>
    have hu : w.start = false := by cases hy : w.start <;> simp_all
    exact type_I_gate _ strict hb (by simp [model,h,hu]) hd
  · next h =>
    exact type_II_gate _ strict hb (by simp [model,h]) hd

theorem all_limits_sign (strict : Bool) :
    (∀ k, 1 ≤ k → passes strict (gamma w.model k)) ↔ passes strict w.initialTest := by
  rw [← w.initial_sign strict]
  have hz (k : ℕ) : column w.model (w.correction true) k = gamma w.model k := by
    simp [column, scale, correction, div_self (show (k:ℝ)+1≠0 by positivity)]
  constructor
  · intro h
    obtain ⟨k,hk,_,he⟩ := w.four_candidate true 1
    rw [← he,hz]
    exact h k hk
  · intro h k hk
    have hu := w.four_le true 1 k le_rfl hk
    rw [hz] at hu
    cases strict with
    | false => exact le_trans h hu
    | true => exact lt_of_lt_of_le h hu

theorem negative_reversal (ht : w.initialTest < 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ ∀ᶠ n in atTop,
      0 < w.words n k ∧ w.words n k^2 < w.words n (k-1)*w.words n (k+1) := by
  have hf : w.fourBest true 1 < 0 := by
    by_contra! h
    exact ht.not_ge ((w.initial_sign false).mp h)
  obtain ⟨k,hk,hu,he⟩ := w.four_fails true 1 le_rfl hf
  refine ⟨k,hk,hu,?_⟩
  filter_upwards [he] with n hn
  refine ⟨hn.1,?_⟩
  have hg := hn.2
  simp only [gap] at hg
  have hl := neg_of_mul_neg_right hg (by positivity)
  exact (one_lt_div (sq_pos_of_pos hn.1)).mp (sub_neg.mp hl)

theorem positive_fixed (ht : 0 < w.initialTest) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n in atTop,
      0 < w.words n k ∧ w.words n (k-1)*w.words n (k+1) < w.words n k^2 := by
  have hg : 0 < gamma w.model k := (w.all_limits_sign true).mpr ht k hk
  filter_upwards [w.supported_eventually k,(w.degree_tendsto k hk).eventually_const_lt hg]
    with n hu he
  simp only [gap] at he
  have h := pos_of_mul_pos_right he (by positivity)
  exact ⟨hu,(div_lt_one (sq_pos_of_pos hu)).mp (sub_pos.mp h)⟩

end Patterns.Weighted.Family
