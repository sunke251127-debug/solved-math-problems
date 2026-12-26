import Patterns.FifthWinners

/-!
# Exact switches at the beginning of the sequence and around 35

These are rational evaluations of the original finite polynomials.
The proof that no other length can intervene is in FifthMinimum.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set

private theorem enclose (i : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : G a (i+12+1) < G a (i+12)) (hr : G b (i+12) < G b (i+12+1)) :
    switch i ∈ Ioo a b :=
  ⟨(adjacent ha i).1.mp hf,(adjacent hb i).2.2.mp hr⟩

theorem first_switch :
    switch 0 ∈ Ioo (68599641140811160/10^14) (68599641140811161/10^14) := by
  apply enclose 0 (by norm_num) (by norm_num) <;> norm_num [G,left,center,right]

theorem around_35 :
    switch 888 ∈ Ioo (3500013524086538/10^14) (3500013524086539/10^14) ∧
    switch 889 ∈ Ioo (3499946638700072/10^14) (3499946638700073/10^14) := by
  constructor
  · apply enclose 888 (by norm_num) (by norm_num) <;> norm_num [G,left,center,right]
  · apply enclose 889 (by norm_num) (by norm_num) <;> norm_num [G,left,center,right]

variable {Z : ℝ} (w : Family Z)

theorem at_35 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hz : w.z = 35) : winners w = {913} := by
  have h₀ : w.z < switch 888 := by rw [hz]; exact lt_trans (by norm_num) around_35.1.1
  have h₁ : switch 889 < w.z := by rw [hz]; exact lt_trans around_35.2.2 (by norm_num)
  apply single w hb hs hp _ h₁
  rw [band_succ 888]
  exact ⟨h₁.le,h₀⟩

theorem from_686 (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = 2)
    (hz : 686 ≤ w.z) : winners w = {24} := by
  have h : switch 0 < w.z :=
    first_switch.2.trans (lt_of_lt_of_le (by norm_num : (68599641140811161:ℝ)/10^14 < 686) hz)
  exact single w hb hs hp (by rw [band_zero]; exact h.le) h

end Patterns.Weighted.Fifth.Steps
