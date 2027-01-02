import Patterns.ContactFinite
import Patterns.AxisRecovery
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Passing from a left derivative to a right derivative

The reference has at most one corner on the nonnegative axis.
It cannot occur at a positive first-order root. Off the corner
every finite gap with positive center count is differentiable
relative to the reference.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Low Set Filter Topology Polynomial

variable {P K : ℕ} {t u : ℝ} {c : Center}

def corner (P K : ℕ) (t : ℝ) : Prop :=
  scale 1 K = oddGap (firstOddAtLeast K) (t/(P:ℝ)^2)

theorem corner.unique (ht : corner P K t) (hu : corner P K u)
    (hp : 1 ≤ P) (hk : 1 ≤ K) (ht' : 0 ≤ t) (hu' : 0 ≤ u) : t = u := by
  have he := Eq.trans (Eq.symm ht) hu
  rcases lt_trichotomy t u with h|h|h
  · exact ((oddGap_strict (firstOddAtLeast_pos K hk) (by positivity)
      (div_lt_div_of_pos_right h (show 0 < (P:ℝ)^2 by positivity))).ne' he).elim
  · exact h
  · exact ((oddGap_strict (firstOddAtLeast_pos K hk) (by positivity)
      (div_lt_div_of_pos_right h (show 0 < (P:ℝ)^2 by positivity))).ne he).elim

theorem no_corner (hp : 1 ≤ P) (ht : 0 ≤ t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) : ¬corner P K t :=
  (odd_active hp ht (odd_le_succ K) (firstOddAtLeast_odd K) he.le).ne'

theorem Law.smooth (f : Law) (h : 0 < aeval t f.den) :
    DifferentiableAt ℝ f.value t :=
  (f.num.differentiable_aeval t).div (f.den.differentiable_aeval t) h.ne'

theorem center_smooth (hi : 0 < c.row t c.k) : DifferentiableAt ℝ c.gap t := by
  apply ((centerLaw c).smooth (center_den c hi)).congr_of_eventuallyEq
  filter_upwards [(c.continuous_row c.k).continuousAt.eventually
    (lt_mem_nhds hi)] with z hz
  exact (center_value c hz).symm

theorem reference_smooth (ht : 0 < t) (h : ¬corner P K t) :
    DifferentiableAt ℝ (reference P K) t := by
  let j := firstOddAtLeast K
  let f := flatLaw K
  let g := oddLaw P j
  have hf := f.smooth (flat_den K t)
  have hg := g.smooth (odd_den P j ht.le)
  have hn : f.value t ≠ g.value t := by
    rw [flat_value,odd_value _ _ ht.le]
    exact h
  rcases hn.lt_or_gt with hfg|hgf
  · apply hf.congr_of_eventuallyEq
    filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt hfg,lt_mem_nhds ht]
      with z hz hz'
    rw [flat_value,odd_value _ _ hz'.le] at hz
    rw [flat_value]
    exact min_eq_left hz.le
  apply hg.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt hgf,lt_mem_nhds ht]
    with z hz hz'
  rw [flat_value,odd_value _ _ hz'.le] at hz
  rw [odd_value _ _ hz'.le]
  exact min_eq_right hz.le

theorem contact.downward (hc : contact P K c t) (ht : 0 < t)
    (hs : ¬corner P K t) (hd : Drops (c.diff P K) t) : downward P K c t := by
  have hx : DifferentiableAt ℝ (c.diff P K) t :=
    (center_smooth hc.2.1).sub (reference_smooth ht hs)
  obtain ⟨a,ha,hn⟩ := hd
  have he := hx.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio t)
  have he' := ha.derivWithin (uniqueDiffWithinAt_Iio t)
  exact ⟨hc,_,hx.hasDerivAt.hasDerivWithinAt,(he.symm.trans he').trans_lt hn⟩

end Patterns.Weighted.Joint
