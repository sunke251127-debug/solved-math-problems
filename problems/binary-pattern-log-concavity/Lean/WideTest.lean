import Patterns

/-! Extreme activities. Four columns really are needed at cutoff one.
The calculations below concern the fixed-column limits. -/

open Patterns Patterns.Weighted Patterns.Weighted.Family Filter Topology
noncomputable section

private def shortI : Family 20 := ⟨true,false,0,1,by decide,20,by norm_num,le_rfl⟩
private def shortII : Family 5 := ⟨false,true,0,1,by decide,5,by norm_num,le_rfl⟩
private def fourI : Family 400 := ⟨true,false,1,1,by decide,400,by norm_num,le_rfl⟩

example (k : ℕ) (hk : 1 ≤ k) :
    -(2121359:ℝ)/758641 ≤ column shortI.model 0 k := by
  have h := shortI.four_le true 1 k le_rfl hk
  change shortI.fourBest true 1 ≤ column shortI.model 0 k at h
  convert h using 1
  norm_num [fourBest, best, correction, cutoff, column, gamma, scale, det, mass, shortI,
    model, min_def]

example : shortI.fourBest false 1 = column shortI.model 0 4 ∧
    column shortI.model 0 4 < shortI.best false 1 ∧
    column shortI.model 0 4 < column shortI.model 0 3 := by
  norm_num [fourBest, best, correction, cutoff, column, gamma, scale, det, mass, shortI,
    model, min_def]

example : shortII.fourBest true 1 = gamma shortII.model 3 ∧
    gamma shortII.model 3 < shortII.best true 1 := by
  norm_num [fourBest, best, correction, cutoff, column, gamma, scale, det, mass, shortII,
    model, min_def]

example : front fourI.model 2 = 2 ∧ switchValue fourI.model 2 < 0 := by
  norm_num [switchValue, front, det, mass, fourI, model]

example {Z : ℝ} (w : Family Z) (useDegree : Bool) :
    IsLeast {v : ℝ | ∃ k, 3 ≤ k ∧ column w.model (w.correction useDegree) k = v}
      (w.best useDegree 3) := w.wide_isLeast useDegree 3 (by decide) (.inl le_rfl)

example {Z : ℝ} (w : Family Z) (hl : 3 ≤ w.a+w.b) :
    w.fourBest false 1 = w.best false 1 :=
  w.four_eq_first false 1 le_rfl (.inr (.inl hl))

example {Z : ℝ} (w : Family Z) (h : w.base=w.start) (K : ℕ) (hK : 1 ≤ K) :
    w.fourBest false K = w.best false K :=
  w.four_eq_first false K hK (.inr (.inr h))

example : ∃ k, 1 ≤ k ∧ k ≤ 1+3 ∧
    ∀ᶠ n in atTop, 0 < shortI.words n k ∧ shortI.gap false n k < shortI.best false 1 := by
  apply shortI.four_fails false 1 le_rfl
  norm_num [fourBest, best, correction, cutoff, column, gamma, scale, det, mass, shortI,
    model, min_def]

-- At 23/4 the very first column still has positive limit in type II.
private def nearII : Family 6 := ⟨false,true,0,1,by decide,23/4,by norm_num,by norm_num⟩
private def edgeI : Family 36 := ⟨true,false,1,2,by decide,36,by norm_num,le_rfl⟩

example : 0 < gamma nearII.model 1 ∧ nearII.initialTest < 0 := by
  norm_num [gamma, mass, det, initialTest, nearII, model, thirdTest, min_def]

example : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ ∀ᶠ n in atTop,
    0 < nearII.words n k ∧ nearII.words n k^2 < nearII.words n (k-1)*nearII.words n (k+1) :=
  nearII.negative_reversal (by norm_num [initialTest, nearII, model, thirdTest, min_def])

example : edgeI.initialTest = 0 ∧ gamma edgeI.model 2 = 0 := by
  norm_num [initialTest, edgeI, model, thirdTest, gamma, mass, det]

example (k : ℕ) (hk : 1 ≤ k) : 0 ≤ gamma edgeI.model k :=
  (edgeI.all_limits_sign false).mpr (by norm_num [passes, initialTest, edgeI, model, thirdTest]) k hk

example (k : ℕ) (hk : 1 ≤ k) : ∀ᶠ n in atTop,
     0 < shortII.words n k ∧ shortII.words n (k-1)*shortII.words n (k+1) < shortII.words n k^2 :=
   shortII.positive_fixed (by norm_num [initialTest, shortII, model, thirdTest, min_def]) k hk
