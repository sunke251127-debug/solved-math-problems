import Patterns

/-! Equality of the column limit with zero does not determine the sign of
the literal gap. Test both sides of the correction and a short reversal. -/

noncomputable section
open Filter Patterns.Weighted Patterns.Weighted.Eventual

example (P : ℕ) : ∃! J, FirstOpen P J := first_open P

example : FirstOpen 1 19 ∧ FirstOpen 2 109 ∧ FirstOpen 3 757 :=
  ⟨first_open_one,first_open_two,first_open_three⟩

example (w : Family (1/2)) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n in atTop, 0 < w.words n k ∧ 0 < w.gap false n k := by
  have ht : Critical 1 (1/2) := by
    exact ⟨by decide,by norm_num,by norm_num [Low.oddGap,Switch.loss,Switch.pol,scale]⟩
  have h : passes 1 1 (1/2) :=
    (first_open_one.passes_iff le_rfl ht (by norm_num)).mpr (by norm_num)
  exact all_columns le_rfl (by norm_num) le_rfl le_rfl (by decide) (by decide) h w w.hp hk

example {t : ℝ} (ht : Critical 17 t) (w : Family t) (k : ℕ) (hk : 16 ≤ k) :
    ∀ᶠ n in atTop, 0 < w.words n k ∧ 0 < w.gap false n k := by
  have h := first_open_one.columns (K:=16) le_rfl ht.pos.le
    (by decide) (by decide) (by decide) ht ht.pos.le
  exact h.mpr (by norm_num) w k w.hp w.hz hk

example {t : ℝ} (ht : Critical 19 t) (w : Family t) (hb : w.base = true)
    (hs : w.start = true) (hp : w.a+w.b=1) (hz : w.z=t) :
    ∀ᶠ n in atTop, 0 < w.words n 19 ∧ w.gap false n 19 < 0 := by
  have h : ¬ passes 1 19 t := by
    rw [first_open_one.passes_iff le_rfl ht ht.pos.le]
    norm_num
  exact rejected_words le_rfl ht.odd h w hb hs hp hz

example {t : ℝ} (ht : Critical 109 t) :
    ¬ ∃ᶠ n : ℕ in atTop, ∀ (w : Family (4*t)) (k : ℕ),
      2 ≤ w.a+w.b → 0 ≤ w.z → 108 ≤ k → 0 < w.words n k → 0 ≤ w.gap false n k := by
  have ht' := ht.pos
  have hu : 0 ≤ 4*t := by positivity
  intro h
  have e := necessary (P:=2) (K:=108) (by decide) hu (by decide) ht.odd hu h
  rw [first_open_two.passes_iff (by decide) ht hu] at e
  norm_num at e

example : 0 < witness.words 35 17 ∧ witness.gap false 35 17 < 0 :=
  reversal.1

example : ∀ᶠ n in atTop, 0 < witness.words n 17 ∧ 0 < witness.gap false n 17 :=
  reversal.2 witness 17 le_rfl
