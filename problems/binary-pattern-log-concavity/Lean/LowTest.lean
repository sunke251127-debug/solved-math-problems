import Patterns

/-! Tests of the critical equality, strict failure above it, and a large odd
index. The assertions about literal words in this file use the descending
three-letter extra at score three. -/

noncomputable section
open Filter Patterns.Weighted Patterns.Weighted.Low

example : ∃! t : ℝ, 0 < t ∧ oddGap 3 t = 1/8 :=
  oddGap_root (by decide) (by norm_num) (by norm_num [scale])

example {z : ℝ} (hz : 0 ≤ z) :
    (∀ (v : Family z) (k : ℕ), 1 ≤ v.a+v.b → 2 ≤ k →
      1/8 ≤ column v.model (v.correction false) k) ↔ z ≤ 3/2 := by
  rw [column_test 1 (by decide) z hz 2 3 (by decide) (by decide) (by decide)
    (by decide) (by norm_num [scale])]
  norm_num
  exact oddGap_le_iff (by decide) (by norm_num)
    (by norm_num [oddGap,Switch.loss,Switch.pol,scale]) hz

example (N : ℕ) :
    let v := Family.shortest 1 (by decide) (3/2) (by norm_num)
    ∀ n : ℕ, N ≤ n → 0 < v.words n 3 → 1/8 < v.gap false n 3 := by
  let v := Family.shortest 1 (by decide) (3/2) (by norm_num)
  exact (third_eighth v rfl rfl (by decide) N).mpr le_rfl

example :
    let v := Family.shortest 1 (by decide) (15001/10000) (by norm_num)
    ∀ᶠ n in atTop, 0 < v.words n 3 ∧ v.gap false n 3 < 1/8 := by
  apply oddGap_fails 1 (by decide) (15001/10000) (by norm_num) 3 (by decide)
  norm_num [oddGap,Switch.loss,Switch.pol,scale]

example (N : ℕ) :
    let v := Family.shortest 1 (by decide) (1682615/1000000) (by norm_num)
    ∀ n : ℕ, N ≤ n → 0 < v.words n 3 → 0 < v.gap false n 3 := by
  let v := Family.shortest 1 (by decide) (1682615/1000000) (by norm_num)
  exact (third_positive v rfl rfl (by decide) N).mpr (by norm_num [v,Family.shortest])

example :
    8 * (10003 : ℝ) * (2 * 10001 + 3) * Switch.loss 10001 (9/4) < 1 := by
  simpa only [Nat.cast_ofNat, show (10001:ℝ) + 2 = 10003 by norm_num] using
    (tail_loss 10001 (by decide) (by decide)).2

example : Growth (1/4) 2 (Patterns.Weighted.Avoid.step 1000) :=
  growth_step 1000 (by norm_num)
