import Patterns.AxisFlowRemoteRange

/-!
# The density deficit at a possible remote exit

The density comparison is made at the unique saddle
of the actual row. A remaining exit has to lose more
than one sixtieth in passing to the finite row.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

def remoteObstacle (P K : ℕ) (c : Center) (z : ℝ) : Prop :=
  remoteExit P K c z ∧ remoteRegion P K z ∧ 18 ≤ c.p ∧
  2*c.k+c.p ≤ c.n+2 ∧ ∃ x, SaddleAt c z x ∧
    c.gap z+1/60 < Density.profile c.p x z

theorem remote_obstacle (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hc : c.p < 55) (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) (h : remoteExit P K c z) :
    remoteObstacle P K c z := by
  have hr := remote_range hp hk hc ha h
  have hs := h.1.2.2.1.1
  have hu : 18 ≤ c.p := hr.1.trans hs.1
  have hz := zero_lt_one.trans (h.1.arithmetic hp (by omega)).2
  have ht := (AxisFlow.length hp (by omega : 1 ≤ K) hz.le hs (by omega : 8 ≤ c.p) h.1.2.2.1.2.2.le).2
  unfold Recovery.total at ht
  obtain ⟨x,hx,_⟩ := saddle_word (by omega : 3 ≤ c.p) hz h.1.rows
  refine ⟨h,hr,hu,by omega,x,hx,?_⟩
  have he := compact_density (show 0 < c.p from c.hp) (by omega) hx.1.1 hx.1.2 hz
  linarith only [he,h.2.2.1]

theorem small_parameter_alternatives (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ (compactEntry P K c z ∨ remoteObstacle P K c z) := by
  obtain ⟨c,hs,hc,z,hz,ha,ht⟩ := remote_witness hp hk hn
  exact ⟨c,hs,by omega,z,hz,ha,ht.imp id (remote_obstacle hp hk hc ha.le)⟩

theorem compact_entry_needed (hp : 1 ≤ P) (hk : 1000000000000000000 ≤ K)
    (hl : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ)) (hn : ¬AtMostTwo (valid P K)) :
    ∃ c : Center, c.fits P K ∧ c.p ≤ 54 ∧ ∃ z, 1 < z ∧
      0 < firstCoeff P (firstOddAtLeast K) z ∧ compactEntry P K c z := by
  obtain ⟨c,hs,hc,z,hz,ha,ht|ht⟩ := small_parameter_alternatives hp hk hn
  · exact ⟨c,hs,hc,z,hz,ha,ht⟩
  rcases hl with hh|hh
  · have := ht.2.1.1
    omega
  exact ((remote_cutoff ht.2.1).not_ge hh).elim

end Patterns.Weighted.AxisFlow
