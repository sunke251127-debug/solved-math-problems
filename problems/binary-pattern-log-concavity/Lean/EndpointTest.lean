import Patterns

/-! At the sharp endpoint all finite third scores remain strict. Test the
two rational neighbors of the root and an activity outside the interval
used for the finite minimizers. Also exercise the shifted kernel at z=9/2. -/

noncomputable section
open Filter Patterns.Weighted Patterns.Weighted.Threshold
open Patterns.Conv Patterns.Length Patterns.Weighted.Endpoint

example : ∃! t : ℝ, 0 < t ∧ quartic t = 0 := quartic_root

example (N : ℕ) {z : ℝ} (hz : 0 < z) (he : quartic z = 0) :
    let v := Family.shortest 1 (by decide) z hz.le
    ∀ n, N ≤ n → 0 < v.words n 3 → boundary z < v.gap false n 3 := by
  let v := Family.shortest 1 (by decide) z hz.le
  exact (third_endpoint v rfl rfl rfl N).mpr he.le

example :
    let v := Family.shortest 1 (by decide) (4413436023838113/10^15) (by norm_num)
    ∀ n, 1 ≤ n → 0 < v.words n 3 → boundary v.z < v.gap false n 3 := by
  let v := Family.shortest 1 (by decide) (4413436023838113/10^15) (by norm_num)
  exact (third_endpoint v rfl rfl rfl 1).mpr (by norm_num [v,Family.shortest,quartic])

example :
    let v := Family.shortest 1 (by decide) (4413436023838114/10^15) (by norm_num)
    ∀ᶠ n in atTop, 0 < v.words n 3 ∧
      v.gap false n 3 < Family.envelope 1 (by decide) v.z v.hz 2 := by
  let v := Family.shortest 1 (by decide) (4413436023838114/10^15) (by norm_num)
  exact envelope_failure v rfl rfl rfl 2 (Or.inl rfl)
    (by norm_num [v,Family.shortest,quartic])

example :
    let v := Family.shortest 1 (by decide) 100 (by norm_num)
    ∀ᶠ n in atTop, 0 < v.words n 3 ∧ v.gap false n 3 < v.gap false (n+1) 3 ∧
      v.gap false n 3 < boundary 100 := by
  let v := Family.shortest 1 (by decide) 100 (by norm_num)
  exact third_eventually_below v rfl rfl rfl (by norm_num [v,Family.shortest,quartic])

example : Precedes (companion (blend 3 (1/2))) (blend 3 (1/2)) :=
  companion_order _ (by norm_num)

example (n : ℕ) :
    let m := (Family.shortest 3 (by decide) (9/2) (by norm_num)).model
    m.z * convolve (Dimer.domino 3) (Dimer.tiles m 3 2 15) n ≤
      (1/2) * convolve (Avoid.step 3) (Dimer.tiles m 3 2 16) (n+1) := by
  let m := (Family.shortest 3 (by decide) (9/2) (by norm_num)).model
  exact domino_mass m 3 2 15 n (by norm_num) (by norm_num [m,Family.model,Family.shortest])

example (n : ℕ) (hn : 7 ≤ n) :
    let v := Family.shortest 1 (by decide) 0 le_rfl
    let w := Family.shortest 1 (by decide) 100 (by norm_num)
    w.gap false n 3 < v.gap false n 3 := by
  let v := Family.shortest 1 (by decide) 0 le_rfl
  let w := Family.shortest 1 (by decide) 100 (by norm_num)
  exact third_strict_anti v w rfl rfl rfl rfl rfl rfl (by norm_num [v,w,Family.shortest]) n hn

example (N : ℕ) :
    let w := Family.shortest 1 (by decide) (9/2) (by norm_num)
    ∃ M : ℕ, N ≤ M ∧ 0 < w.words M 3 ∧ w.gap false M 3 < boundary w.z ∧
      ∀ n : ℕ, N ≤ n → 0 < w.words n 3 → w.gap false M 3 ≤ w.gap false n 3 := by
  let w := Family.shortest 1 (by decide) (9/2) (by norm_num)
  obtain ⟨j,_,_,h⟩ := third_tail w rfl rfl rfl le_rfl (by norm_num [quartic,w,Family.shortest])
  obtain ⟨a,b,c⟩ := h N
  exact ⟨max N (j+7),le_max_left _ _,a,b,fun n hn hi => (c w rfl rfl rfl le_rfl n hn hi).1⟩
