import Patterns.FifthExamples

/-!
# Checking every displayed length in 05-switches.md

Two rational comparisons decide a global minimum over all lengths,
including the example beyond a billion. The first length below the
column limit at weight 35 is distinct from the minimizing length.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Low

variable {Z : ℝ} (w : Family Z)

theorem isolated (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    {z : ℝ} (hz : 0 < z) (hw : w.z = z) (i : ℕ)
    (hl : G z (i+13) < G z (i+12)) (hr : G z (i+13) < G z (i+14)) :
    winners w = {i+25} := by
  have ha := (adjacent hz i).1.mp hl
  have hc := (adjacent hz (i+1)).2.2.mp hr
  apply single w hb hs hp (i:=i+1)
  · rw [band_succ,hw]
    exact ⟨hc.le,ha⟩
  · rwa [hw]

theorem length_5537 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hw : w.z = 69/2) : winners w = {5537} := by
  apply isolated w hb hs hp (by norm_num : (0:ℝ) < 69/2) hw 5512
    <;> norm_num [G,left,Fifth.center,right]

theorem length_83735 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hw : w.z = 3441/100) : winners w = {83735} := by
  apply isolated w hb hs hp (by norm_num : (0:ℝ) < 3441/100) hw 83710
    <;> norm_num [G,left,Fifth.center,right]

theorem length_1529099 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hw : w.z = 8601/250) : winners w = {1529099} := by
  apply isolated w hb hs hp (by norm_num : (0:ℝ) < 8601/250) hw 1529074
    <;> norm_num [G,left,Fifth.center,right]

theorem length_1039011070 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hw : w.z = 34403653/1000000) : winners w = {1039011070} := by
  apply isolated w hb hs hp (by norm_num : (0:ℝ) < 34403653/1000000) hw 1039011045
    <;> norm_num [G,left,Fifth.center,right]

theorem value_35 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hw : w.z = 35) : w.gap false 913 5 =
      -13442540360813853185649139444894616898 / 4667813129178566746177674667493928121 := by
  rw [show 913 = 901+12 by rfl,(literal w hb hs hp 901).2,hw]
  norm_num [G,left,Fifth.center,right]

theorem first_below (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hw : w.z = 35) :
    IsLeast {n | 0 < w.words n 5 ∧ w.gap false n 5 < oddGap 5 (w.z/2^2)} 461 := by
  have hz : 0 < (35:ℝ) := by norm_num
  have hv : (35:ℝ) < switch 888 := lt_trans (by norm_num) around_35.1.1
  have h₀ : oddGap 5 ((35:ℝ)/2^2) < G 35 448 := by
    rw [target hz.le]
    norm_num [G,mass5,left,Fifth.center,right]
  have hm (i : ℕ) (hi : i < 448) : G 35 (i+1) < G 35 i := by
    rcases lt_or_ge i 12 with h|h
    · exact early hz h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact (adjacent hz j).1.mpr (hv.trans_le (switch_anti.antitone (by omega)))
  have hdown (i : ℕ) (hi : i ≤ 448) : G 35 448 ≤ G 35 i := by
    have h : ∀ j, i ≤ j → j ≤ 448 → G 35 j ≤ G 35 i := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j hj ih => exact fun h => (hm j (by omega)).le.trans (ih (by omega))
    exact h 448 hi le_rfl
  constructor
  · obtain ⟨hi,h⟩ := literal w hb hs hp 449
    refine ⟨hi,?_⟩
    rw [show 461=449+12 by rfl,h,hw,target hz.le]
    norm_num [G,mass5,left,Fifth.center,right]
  · rintro n ⟨hi,hg⟩
    by_contra! hn
    rw [all_lengths w hb hs hp n hi,hw] at hg
    exact hg.not_ge (h₀.le.trans (hdown _ (by omega)))

end Patterns.Weighted.Fifth.Steps
