import Patterns.AvoidLiteral

/-! Literal tests across all four orientations, including short rows
where a long-word estimate cannot be used. -/

noncomputable section
namespace Patterns.Weighted

private def law (b s : Bool) : Family := ⟨b,s,2,3,by decide,0,le_rfl,zero_le_one⟩

example : 0 < (law false true).words 6 3 ∧ ¬0 < (law true false).words 6 3 := by
  rw [(law false true).avoid_support rfl _ _ (by decide),
    (law true false).avoid_support rfl _ _ (by decide)]
  decide

example : (law true false).finiteCross 7 3 := by
  apply Family.avoid_cross _ rfl _ _ (by decide) (by decide)
  exact ((law true false).avoid_support rfl _ _ (by decide)).mpr (by decide)

example : 1 < (law false false).gap true 4 2 := by
  apply (law false false).avoid_degree rfl _ _ (by decide) (by decide)
  exact ((law false false).avoid_support rfl _ _ (by decide)).mpr (by decide)

example : sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ n ∧ 4 ≤ k ∧
    0 < (law true true).words n k ∧ x = (law true true).gap false n k} = 5/6 := by
  rw [(law true true).avoid_sInf_formula rfl _ _ (by decide)]
  norm_num [scale,Family.correction,law,Family.model]

example : (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 0 < (law false true).words n k →
    1 < (law false true).gap false n k) := by
  rw [(law false true).avoid_uniform_iff rfl _ _ le_rfl,
    (law false true).avoid_best rfl _ _ le_rfl]
  norm_num [scale,Family.correction,law,Family.model]

end Patterns.Weighted
