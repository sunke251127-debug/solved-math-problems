import Patterns.PermanentCut
import Patterns.RecoveryClassification

/-!
# A box of at most eleven scores in each orientation

For j≤P the weak slope comparison already forces an exceptional
pair. The shorter length never works, even for these pairs.
At the longer length the pattern is shortest and k<15.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Recovery

variable {c : Center} {P K : ℕ}

theorem exceptional (hc : c.fits P K) (hj : firstOddAtLeast K ≤ P)
    (he : Space.possible P K c) : Slope.Exceptional P K := by
  by_contra h
  exact excluded ⟨hj,h⟩ hc he

theorem bounds (h : Slope.Exceptional P K) :
    5 ≤ P ∧ P ≤ 7 ∧ 4 ≤ K ∧ K ≤ 6 ∧ firstOddAtLeast K ≤ 7 ∧
      (P ≤ 6 → firstOddAtLeast K ≤ 5) := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩) <;> decide

theorem smaller (h : Space.Strip c 0 0) (hc : c.fits P K)
    (hj : firstOddAtLeast K ≤ P) (hk : 4 ≤ c.k) :
    Space.pressure P K c 0 0 < Space.threshold c 0 0 := by
  have ht := total_cases c
  have hb := h.room
  have hw := h.wide
  have hf := Space.boundary_le c
  have h₀ := odd_le_succ K
  have h₁ := hc.2
  have hm : Space.center c 0 0 = ways (total c) (c.p-4+0) :=
    bracket_zero hf (by omega : 1 ≤ c.k+degreeShift c+(c.k+rowShift c)) _
  have hr : Space.right c 0 0 = ways (total c+2) (c.p-4+0-2) := by
    rw [Space.right,Space.countAt,bracket_zero hf (by omega),
      show c.k+1+degreeShift c+(c.k+1+rowShift c)=total c+2 by unfold total; omega]
  have he := Recovery.first (by omega : 3 ≤ c.k) hc.1 hj (by omega) hb (by omega)
  unfold Space.pressure Space.threshold
  apply compare_flat hb hm.ge hr.le
  apply combined (by omega) hb ht
  calc
    _ ≤ (c.k-2)*((2*c.k-3)*ceiling c.k (c.p-4+0)) :=
      Nat.mul_le_mul (left_first (c:=c) (by omega)) he
    _ = line c.k*ceiling c.k (c.p-4+0) := by rw [line,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold allowance; split <;> omega)

theorem restrict (h : Space.Strip c 0 1) (hc : c.fits P K) (hs : Slope.Exceptional P K)
    (he : Space.threshold c 0 1 ≤ Space.pressure P K c 0 1) :
    c.p=P ∧ c.k<15 := by
  obtain ⟨hP,_,hK,_,hj,h5⟩ := bounds hs
  have hk := hK.trans hc.2
  have ht := total_cases c
  have hb := h.room
  have hw := h.wide
  have hf := Space.boundary_le c
  have hi := (odd_le_succ K).trans (Nat.add_le_add_right hc.2 1)
  by_contra hbad
  have h₁ := cut hk hP hc.1 hj h5 hi (by omega : c.p=c.p-4+1+3) hbad
  have h₂ := either_total hk hb ht (left_second (c:=c) (by omega)) h₁
  have hm : Space.center c 0 1 = ways (total c) (c.p-4+1) :=
    bracket_zero hf (by omega : 1 ≤ c.k+degreeShift c+(c.k+rowShift c)) _
  have hr : Space.right c 0 1 = ways (total c+2) (c.p-4+1-2) := by
    rw [Space.right,Space.countAt,bracket_zero hf (by omega),
      show c.k+1+degreeShift c+(c.k+1+rowShift c)=total c+2 by unfold total; omega]
  exact he.not_gt (compare_flat hb hm.ge hr.le h₂)

end Patterns.Weighted.Permanent
