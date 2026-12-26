import Patterns.BulkWitness

/-! An upper certificate for the second threshold. -/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

private lemma sign56 :
    levelPoly 56 0.8729076212731 1187224.09485 0.77847684 < 0 := by
  norm_num [levelPoly]

private lemma moments56 :
    1+mean 56 0.77847684 ≤ 4.51415518892716 ∧
    geom ((0.77847684:ℝ)^56) ≤ 0.0000008123802671743907 := by
  norm_num [mean,geom]

theorem fifty_six : critical 56 < 1187224.09485 := by
  apply upper_test (p := 56) (x := 0.77847684) (e := 0.8729076212731)
    (z := 1187224.09485) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) sign56
  have hm : 0 ≤ 1+mean 56 0.77847684 :=
    add_nonneg zero_le_one (mean_nonneg (by decide) (by norm_num) (by norm_num))
  apply le_trans (add_le_add
    (excess_mono (Nat.cast_nonneg 56) hm moments56.1
      (by norm_num : (0:ℝ) < 0.8729076212731) (by norm_num))
    (mul_le_mul_of_nonneg_left moments56.2
      (show (0:ℝ) ≤ ((↑(56:ℕ):ℝ)+1+0.8729076212731)*↑(56:ℕ) by norm_num)))
  norm_num [excess]

end Patterns.Density.Peak
