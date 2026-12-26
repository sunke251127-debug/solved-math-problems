import Patterns.SecondSign
import Patterns.AxisBracket

/-!
# Bracketing a root and certifying its second-order sign

The first-order integer recurrence locates the unique root.
The moment registers then bound the second correction on the
entire bracket, uniformly over all descending splits.
-/

namespace Patterns.Weighted.Second.Bounds
open Axis Set

def Check (P j a d : ℕ) (above : Bool) : Prop :=
  1 ≤ P ∧ P < j ∧ j%2 = 1 ∧ 1 ≤ d ∧
  0 < IntegerTest.value P (j-1) a d ∧ IntegerTest.value P (j-1) (a+1) d ≤ 0 ∧
  if above then (totals P d (a+1) (j-1)).2 < (totals P d a (j-1)).1
  else (totals P d (a+1) (j-1)).1 < (totals P d a (j-1)).2

instance (P j a d : ℕ) (above : Bool) : Decidable (Check P j a d above) := by
  unfold Check
  infer_instance

variable {P j a d : ℕ} {above : Bool} {t : ℝ}

theorem locate (h : Check P j a d above) (ht : 0 < t) (he : firstCoeff P j t = 0) :
    t ∈ Ioc ((a:ℝ)/d) (((a+1:ℕ):ℝ)/d) := by
  obtain ⟨hp,hj,ho,hd,h₁,h₂,_⟩ := h
  have hb (k : ℕ) : 0 < IntegerTest.value P (j-1) k d ↔ (k:ℝ)/d < t := by
    have hv := IntegerTest.positive_iff hp (by omega : (j-1+1)%2=1) k hd
    rw [show j-1+1=j by omega] at hv
    exact hv.trans (coeff_sign hp (by omega) ht he (by positivity)).1
  exact ⟨(hb a).mp h₁,le_of_not_gt fun hl => h₂.not_gt ((hb (a+1)).mpr hl)⟩

theorem certify (h : Check P j a d above) {Z : ℝ} (w : Family Z)
    (hb : w.base = true) (hs : w.start = true) (hp : w.a+w.b = P)
    (ht : 0 < w.z) (he : firstCoeff P j w.z = 0) :
    if above then 0 < correction w j else correction w j < 0 := by
  obtain ⟨hl,hr⟩ := locate h ht he
  obtain ⟨hP,hj,_,hd,_,_,h⟩ := h
  have hh := sign w hd hb hs hp hl.le hr (j-1)
  rw [show j-1+1=j by omega] at hh
  cases above
  · exact hh.2 h
  · exact hh.1 h

theorem root_sign (h : Check P j a d above) :
    ∃ t ∈ Ioc ((a:ℝ)/d) (((a+1:ℕ):ℝ)/d), 0 < t ∧ firstCoeff P j t = 0 ∧
      ∀ (w : Family t), w.base = true → w.start = true → w.a+w.b = P → w.z = t →
        if above then 0 < correction w j else correction w j < 0 := by
  obtain ⟨t,⟨ht,he⟩,_⟩ := (root_iff h.1 (j:=j) (by have := h.2.1; omega)).mpr h.2.1
  refine ⟨t,locate h ht he,ht,he,?_⟩
  intro w hb hs hp hw
  exact certify h w hb hs hp (hw.symm ▸ ht) (hw.symm ▸ he)

end Patterns.Weighted.Second.Bounds
