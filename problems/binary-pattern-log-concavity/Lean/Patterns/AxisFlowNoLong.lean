import Patterns.AxisFlowEnough
import Patterns.AxisFlowTightMean

/-!
# Excluding every long word from the high-cutoff contact test

Both the ordinary and the marked boundary cases
are covered, including a vanishing first correction.
The theorem on a single center only uses the two
reference estimates, not a count of components.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {P K p r s j n i : ℕ} {c : Center} {u v x y a b z : ℝ}

theorem long_back (hp : 55 ≤ c.p) (hk : 278 ≤ K) (hP : 1 ≤ P) (hc : c.fits P K)
    (hz : 0 ≤ z) (hl : LongWord c) (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z)
    (hx : 700 ≤ z/(P:ℝ)^2) (ht : reference P K z < 944/1000)
    (hu : 10^28 ≤ z/(P:ℝ)^2 → reference P K z < 1/5) : reference P K z < c.gap z := by
  by_contra! hg
  have hK : 1 ≤ K := by omega
  have he := (long_contact hP hK hc hp (hk.trans hc.2) hz hg hl).1
  have ho := (long_contact hP hK hc hp (hk.trans hc.2) hz hg hl).2.1
  obtain ⟨hr,hs,hd⟩ := slot_range c
  have hh : LongRange c.p (usable c) (slotsAt c) (orderAt c) :=
    ⟨long_reserve hP hK hc hp (hk.trans hc.2) hl hz hg,hl,by omega⟩
  apply mean_contact hp hk hP hc hz hl hg ha hx ht hu
  refine hh.enough (c.atWeight z hz).model (center_width c hz) (boundary_range c hz).1 ?_ ho
  rw [center_width c hz,he]
  exact hx

theorem Tight.not_long (h : Tight P K z c) (hp : 1 ≤ P) (hk : 278 ≤ K)
    (ha : 0 ≤ firstCoeff P (firstOddAtLeast K) z) : ¬LongWord c := by
  intro hl
  obtain ⟨hz,he⟩ := h.misses_mean hp hk ha hl
  obtain ⟨hb,hf|⟨ht,_,hx,_⟩⟩ := h
  · exact hf.2.2 hl
  have hc := ht.2.2.1.1
  have hg := ht.2.2.1.2.2.le
  obtain ⟨hr,hs,hd⟩ := slot_range c
  have hh : LongRange c.p (usable c) (slotsAt c) (orderAt c) :=
    ⟨long_reserve hp (by omega) hc hb.1 hb.2.1 hl hz hg,hl,by omega⟩
  obtain ⟨hw,ho,_⟩ := hb.2.2.2.2.2 hl
  apply he
  refine hh.enough (c.atWeight z hz).model (center_width c hz) (boundary_range c hz).1 ?_ ho
  rw [center_width c hz,hw]
  change 700 ≤ z/(P:ℝ)^2
  rw [le_div_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) P)
    (Nat.cast_le.mpr (le_max_left P 55)) 2) (by norm_num : (0:ℝ) ≤ 756)
  linarith only [hu,hx,sq_nonneg (P:ℝ)]

end Patterns.Weighted.AxisFlow
