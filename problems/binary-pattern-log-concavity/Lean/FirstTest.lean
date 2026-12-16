import Patterns

/-! Tests at the first score, including the shortest nonsparse row,
an internal weight, an infimum and a zero-padded comparison. -/

namespace Patterns.TwoRun

example : count 2 2 4 0 = 3 ∧ count 2 2 4 1 = 5 ∧ count 2 2 4 2 = 0 := by
  decide +kernel

example : (47:ℝ)/49 < scaled 2 2 4 1 := by
  have h := first_column_bound 1 1 4 (by decide) (by decide +kernel)
  norm_num [column,C] at h ⊢
  exact h

end Patterns.TwoRun

noncomputable section
namespace Patterns.Weighted

private def four : Family := ⟨true,true,1,1,by decide,1,by norm_num,by norm_num⟩
private def three : Family := ⟨true,false,0,1,by decide,2/3,by norm_num,by norm_num⟩

example : sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ 0 < four.words n 1 ∧ x = four.gap false n 1} =
    1/3 := by
  rw [four.first_sInf]
  norm_num [four,Family.model,Family.correction,column,scale,gamma,det,mass]

example : sInf {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ 0 < three.words n 1 ∧ x = three.gap true n 1} =
    7/8 := by
  rw [three.first_sInf]
  norm_num [three,Family.model,Family.correction,column,scale,gamma,det,mass]

example (w : Family) (hp : 2 ≤ w.a+w.b) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ w.firstMinor n := by
  rw [← not_lt, w.first_reversal_iff n hn]
  exact fun h => by omega

end Patterns.Weighted
