import Patterns.AxisFlowSpeedSlope
import Patterns.AxisFlowShortLog

/-!
# A restricted obstruction with no gap derivative in the inequalities

At a recovery use the bound from the preceding length.
At a departure use the bound from the following length.
This is a necessary condition for a third component.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand AxisPressure LocalAxis

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

theorem short_contact_data {s : Side} (h : Point P K s z c)
    (hP : 1 ≤ P) (hK : 1 ≤ K) (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hl : Below c) :
    AboveFloor c ∧ (∀ t : ℕ, 2 ≤ t → t ≤ c.p → lengthFloor c t z) ∧
      lowerFall c z ≤ fall c.gap z ∧ fall c.gap z ≤ upperFall c z := by
  have hz := zero_lt_one.trans (h.arithmetic hP hK).2
  have hg := h.2.2.1.2.2.le
  exact ⟨above_floor hP h.2.2.1.1 hp hk hl.short hz.le hg,
    fun _ ht hw => floor_of_le ht hw (by omega) hz.le hg,
    slope_range h hz (by omega) (by omega) hl⟩

def LengthObstruction (P K : ℕ) (z : ℝ) (c : Center) : Prop :=
  Below c ∧ AboveFloor c ∧ (∀ t : ℕ, 2 ≤ t → t ≤ c.p → lengthFloor c t z) ∧
    z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2) ∧
    ((Point P K .left z c ∧ z/(c.p:ℝ)^2 < 506 ∧ 966/1000 < c.gap z ∧
        lowerFall c z < 3/100) ∨
     (Point P K .right z c ∧ 756*(P:ℝ)^2 < z ∧ c.gap z < 944/1000 ∧
        (c.gap z < 0 ∨ z/(c.p:ℝ)^2 < (c.k:ℝ)^2/36) ∧ 1/4 < upperFall c z))

theorem length_witness (hp : 55 ≤ P) (hk : 278 ≤ K) (hn : ¬AtMostTwo (valid P K)) :
    ∃ z, 0 < firstCoeff P (firstOddAtLeast K) z ∧ ∃ c : Center,
      LengthObstruction P K z c := by
  obtain ⟨z,hz,c,h,hl,hu⟩ := short_witness hp hk hn
  have hw := h.1.1
  have hs := h.1.2.1
  refine ⟨z,hz,c,hl,?_⟩
  rcases h.2 with ⟨ha,hf,_⟩|⟨ha,hf,he,_⟩
  · obtain ⟨ht,hh,h₁,_⟩ := short_contact_data ha (by omega) (by omega) hw hs hl
    exact ⟨ht,hh,hu,.inl ⟨ha,hf.1,hf.2.1,h₁.trans_lt hf.2.2.1⟩⟩
  obtain ⟨ht,hh,_,h₂⟩ := short_contact_data ha (by omega) (by omega) hw hs hl
  rw [max_eq_left hp] at he
  exact ⟨ht,hh,hu,.inr ⟨ha,he,hf.1,hf.2.2.2,hf.2.1.trans_le h₂⟩⟩

end Patterns.Weighted.AxisFlow
