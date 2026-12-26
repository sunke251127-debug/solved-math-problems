import Patterns.FifthOptimal

/-! Minimal, critical and supercritical weights for score five. -/

open Patterns.Weighted Patterns.Weighted.Axis Patterns.Weighted.Fifth Filter Set

example : (35:ℝ) ∉ valid 2 4 :=
  failure (by norm_num) (.inl rfl) (by norm_num [septic])

example : (35:ℝ) ∉ valid 2 5 :=
  failure (by norm_num) (.inr rfl) (by norm_num [septic])

-- The bracket is strict, with width 10^(-17).
example : ∃ t ∈ Ioo (3440365248857920037/10^17) (3440365248857920038/10^17),
    septic t = 0 ∧ SoleRoot 2 5 t := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := root
  exact ⟨t,enclosure ht he,he,sole ht he⟩

-- The middle split is 1100. All lengths from any chosen N are allowed.
private def middle (t : ℝ) (ht : 0 ≤ t) : Family t :=
  ⟨true,true,1,1,by decide,t,ht,le_rfl⟩

example {t : ℝ} (ht : 0 < t) (he : septic t = 0) (N : ℕ) :
    let w := middle t ht.le
    let g := Low.oddGap 5 (t/2^2)
    IsGLB (tail w N) g ∧ g ∉ tail w N :=
  (tail_iff (middle t ht.le) rfl rfl rfl ht he N).mpr le_rfl

-- The near-edge positive comparison includes the short lengths where
-- the right neighbor vanishes.
example (n : ℕ) (hi : 0 < (middle (172/5) (by norm_num)).words n 5) :
    Low.oddGap 5 ((172/5)/2^2) < (middle (172/5) (by norm_num)).gap false n 5 := by
  apply strict _ rfl rfl rfl _ n hi
  norm_num [middle,septic]

example : ∀ᶠ n in atTop, 0 < (middle 35 (by norm_num)).words n 5 ∧
    (middle 35 (by norm_num)).gap false n 5 < Low.oddGap 5 (35/2^2) := by
  apply above _ rfl rfl rfl
  norm_num [middle,septic]
