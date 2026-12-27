import Patterns.AxisFlowCentralEven
import Patterns.AxisFlowCentralGap

/-!
# Excluding every row of the middle band

The binomial order can exceed the score by one.
That orientation has zero boundary weight, precisely
the case that needs the sharper even comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low

variable {Z : ℝ} {P K p n k i j r s : ℕ} {c : Center} {x z e : ℝ}

theorem Central.even_pair (h : Central p n r s) (m : Model Z)
    (he : r%2=0) (hb : m.boundary ≤ 1) :
    (tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤
      (1+1/((r:ℝ)*(r+2)))*tier m p n r 0 s^2) ∧
    (m.boundary=0 → tier m p n (r-1) 0 s*tier m p n (r+1) 0 s ≤
      (1+0)*tier m p n r 0 s^2) := by
  have hs := h.order
  have hr := h.left
  obtain ⟨j,rfl⟩ : ∃ j, r=2*j+2 := ⟨r/2-1,by omega⟩
  refine ⟨h.even m hb,fun hm => ?_⟩
  rw [add_zero,one_mul]
  exact sub_nonneg.mp (h.even_sign m hb (.inl hm))

theorem central_even (h : CentralWord c)
    (he : slotsAt c % 2 = 0) (hz : 0 ≤ z) : scale 1 c.k < c.gap z := by
  have hk := c.hk
  obtain ⟨hr,hs,hu⟩ := slot_range c
  obtain ⟨hb,hb'⟩ := boundary_range c hz
  have ht := h
  unfold CentralWord at ht
  obtain ⟨hm,hg⟩ := ht.even_pair (c.atWeight z hz).model he hb
  rcases hb' with hb'|hb'
  · have hw := central_target (e:=1/((slotsAt c:ℝ)*(slotsAt c+2))) h hz hm
    rw [hb'] at hw
    exact (target_boundary hk hr).trans_lt hw
  exact (target_flat (by omega : orderAt c ≤ c.k+1)).trans_lt
    (central_target h hz (hg hb'))

theorem central_strict (hP : 1 ≤ P) (hK : 1 ≤ K) (hc : c.fits P K)
    (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hl : 3*(slotsAt c*c.p) ≤ 4*usable c) (hu : usable c ≤ (3*slotsAt c+4)*c.p)
    (hz : 0 ≤ z) : reference P K z < c.gap z := by
  have h := central_word hp hk hl hu
  rcases Nat.mod_two_eq_zero_or_one (slotsAt c) with he|ho
  · exact (FiniteAxis.le_flat hc.2 P z).trans_lt (central_even h he hz)
  exact central_odd hP hK hc h ho hz

end Patterns.Weighted.AxisFlow
