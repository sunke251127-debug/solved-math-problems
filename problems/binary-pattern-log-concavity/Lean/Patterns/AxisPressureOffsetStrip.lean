import Patterns.AxisPressureOffsetLoss
import Patterns.AxisPressureCases

/-!
# A common excluded interval for all starting parameters

Use the four large-pattern certificates when P is at least
55. Below 55 use the first trial at p = 55 with the lower
bound on the original reference. The score of a violating
word can be arbitrarily large.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Axis AxisBand LocalAxis

variable {P K : ℕ} {z : ℝ}

def High (P K : ℕ) : Prop := 278 ≤ K ∧ (55 ≤ P ∨ 45000 ≤ P*K)

theorem offset_dip (hp : 1 ≤ P) (hu : P ≤ 55) (hk : 278 ≤ K)
    (hn : 45000 ≤ P*K) (hl : 506*55^2 ≤ z) (hr : z ≤ 756*55^2) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, Density.profile 55 x z < reference P K z := by
  have hz : 0 < z := by linarith
  have he := (offset_drop hp hu hk hn hz hr).2
  obtain ⟨x,hx,ht⟩ := first_trial.profile_bound (p:=55) (z:=z) le_rfl (by simpa using hl)
  exact ⟨x,hx,ht.trans_le he⟩

theorem full_strip (hp : 1 ≤ P) (hh : High P K)
    (hl : 506*((max P 55:ℕ):ℝ)^2 ≤ z) (hr : z ≤ 756*((max P 55:ℕ):ℝ)^2) (N : ℕ) :
    ∃ c : Center, c.fits P K ∧ c.p = max P 55 ∧ N < c.k ∧
      0 < c.row z c.k ∧ c.gap z < reference P K z := by
  rcases le_or_gt 55 P with hu|hu
  · rw [max_eq_left hu] at hl hr ⊢
    exact excluded_strip hu hh.1 hl hr N
  rw [max_eq_right hu.le] at hl hr ⊢
  rw [Nat.cast_ofNat] at hl hr
  have hn := hh.2.resolve_left hu.not_ge
  obtain ⟨x,hx,he⟩ := offset_dip hp hu.le hh.1 hn hl hr
  have hz : 0 < z := by linarith
  obtain ⟨c,_,_,ha,hb,hs,_,hi,hc⟩ := witness (by decide : 2 ≤ 55) hx hz he (max N K)
  have hl' : c.p=55 := by rw [Center.p,ha,hb,Nat.add_zero]
  exact ⟨c,⟨hu.le.trans hl'.ge,(le_max_right _ _).trans hs.le⟩,hl',
    (le_max_left _ _).trans_lt hs,hi,hc⟩

theorem outside_strip (hp : 1 ≤ P) (hh : High P K) (hv : z ∈ valid P K) :
    z < 506*((max P 55:ℕ):ℝ)^2 ∨ 756*((max P 55:ℕ):ℝ)^2 < z := by
  by_contra! he
  obtain ⟨c,hc,_,_,hi,ht⟩ := full_strip hp hh he.1 he.2 0
  exact ht.not_ge ((valid_iff hp (by have := hh.1; omega) hv.1).mp hv c hc hi)

end Patterns.Weighted.AxisPressure
