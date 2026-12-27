import Patterns.ManyRootsMargin
import Patterns.ManyRootsFamily
import Mathlib.Data.Nat.Choose.Cast

/-!
# The negative sample for every split and orientation

Insert the integer row formulas into the two rational estimates.
Their sum exceeds four after paying for the excluded parts in
the left constant. The sample is the ratio of the two middle
coefficients.
-/

noncomputable section
namespace Patterns.Weighted.ManyRoots
open Axis Space

variable {c : Center}

theorem FamilyAt.positive (h : FamilyAt c) : 0 < pick c.n (total c) :=
  pick_pos (by rw [h.length]; omega)

theorem FamilyAt.slots_pos (h : FamilyAt c) : 0 < (slots c:ℝ) := by
  have := h.headroom.2.1
  exact_mod_cast (by omega : 0 < slots c)

theorem FamilyAt.multiplier (h : FamilyAt c) :
    ((slots c:ℝ)-1)*(((total c:ℝ)-2)*((total c:ℝ)-3)/2) ≤ coeff c (c.k-1) 1 := by
  obtain ⟨ht,hb,_⟩ := h.headroom
  have hu := h.slope
  rw [pick,Nat.cast_choose_two,Nat.cast_sub (by omega : 2 ≤ total c),
    Nat.cast_sub (by omega : 1 ≤ slots c),Nat.cast_one,Nat.cast_ofNat,
    show (total c:ℝ)-2-1=(total c:ℝ)-3 by ring] at hu
  exact hu

theorem FamilyAt.margin (h : FamilyAt c) :
    4*(pick c.n (total c))^2*(slots c:ℝ) <
      ((pick c.n (total c-2)-(slots c:ℝ))*(slots c:ℝ) +
        coeff c (c.k-1) 1*pick c.n (total c))*pick c.n (total c+2) := by
  obtain ⟨ht,hb,hu⟩ := h.headroom
  have ht' : 22 ≤ (total c:ℝ) := by exact_mod_cast ht
  have hb' : 9 ≤ (slots c:ℝ) := by exact_mod_cast hb
  have he : 4 ≤ c.p-2 := by have := h.width; omega
  have he' : 4 ≤ ((c.p-2:ℕ):ℝ) := by exact_mod_cast he
  have hl := lower_ratio (e:=c.p-2) (by omega : 2 ≤ total c)
  have hr := upper_ratio (T:=total c) (by omega : 2 ≤ c.p-2)
  have hw := hundred ht he hu
  rw [← h.length] at hl hr hw
  have hz := h.positive
  have hv : 0 ≤ pick c.n (total c+2) := by unfold pick; positivity
  exact ManyRoots.margin hb' hz hv hw (length_fraction ht' he' hl hr)
    (slope_fraction ht' he' hb' hz.le hv hr h.multiplier)

end Patterns.Weighted.ManyRoots
