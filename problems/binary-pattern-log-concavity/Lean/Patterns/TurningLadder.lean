import Patterns.TurningLaw

/-!
# A common interval for every sufficiently long word

The two kinds of crossings are constructed from separate patches.
We then restrict both to one interval on which the literal word
counts are supported and agree with the rational extension.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

variable {P K : ℕ} {c : Center} {t a : ℝ}

theorem Rate.both (h : Rate (quotient c) t a) (hc : 0 < second (quotient c) t) :
    Crossing t a (second (quotient c) t) (limitTest c) ∧
    Crossing t a (2 * second (quotient c) t) (adjacentTest c) :=
  ⟨h.crossing (regular_one _ h.den) (one_zero _ _) hc,
    h.crossing (regular_two _ h.den) (two_zero _ _) (by positivity)⟩

namespace Target

theorem construction (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hr : Rate (quotient c) t a) (hc : 0 < second (quotient c) t) :
    ∃ d N v w, Ladder P K c t a d N v w := by
  obtain ⟨h₁,h₂⟩ := hr.both hc
  obtain ⟨a₁,v,hv⟩ := h₁.track
  obtain ⟨a₂,w,hw⟩ := h₂.track
  obtain ⟨M,hM⟩ := Joint.rectangle (p:=Identities c) (identities c ht)
  obtain ⟨d,hd,hd₁,hd₂,hi⟩ := closed_right hM hv.patch.pos hw.patch.pos
  have hl := lt_add_of_pos_right t hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop M).and (hv.roots.and (hw.roots.and
      ((hv.tendsto.eventually_lt_const hl).and (hw.tendsto.eventually_lt_const hl))))))
  have hsv := hv.cuts h₁ (N:=N) (fun n hn => (hN n hn).2.2.1)
    (d:=d) (fun n hn => (hN n hn).2.2.2.2.1)
  have hsw := hw.cuts h₂ (N:=N) (fun n hn => (hN n hn).2.2.2.1)
    (d:=d) (fun n hn => (hN n hn).2.2.2.2.2)
  have hs (z) (hz : z ∈ Icc t (t+d)) (n) (hn : N ≤ n) :=
    hi z hz n (hN n hn).2.1
  refine ⟨d,N,v,w,h,ht,he,hr,hc,hd,(hN N le_rfl).1,hsv,hsw,hs,?_,?_⟩
  · intro z hz n hn
    have hl' := (hs z hz n hn).limit
    rw [h.right ht he hz.1] at hl'
    exact order_of_factor (invN_pos (hN n hn).1) hl'
      ((hN n hn).2.2.1.sign hv.patch ⟨hz.1,hz.2.trans (by gcongr)⟩)
  intro z hz n hn
  exact order_of_factor (sub_pos.mpr (invN_anti (hN n hn).1 (Nat.lt_succ_self n)))
    (hs z hz n hn).adjacent
    ((hN n hn).2.2.2.1.sign hw.patch ⟨hz.1,hz.2.trans (by gcongr)⟩)

theorem ladder (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hc : 0 < second (quotient c) t) :
    ∃ a d N v w, Ladder P K c t a d N v w := by
  obtain ⟨a,ha⟩ := h.rate ht he
  exact ⟨a,h.construction ht he ha hc⟩

theorem certified_ladder (h : Target P K c) (ht : 0 < t)
    (he : firstCoeff P (firstOddAtLeast K) t = 0) (hc : Second.positiveCases P K) :
    ∃ a d N v w, Ladder P K c t a d N v w :=
  h.ladder ht he (h.certified ht he hc)

end Target
end Patterns.Weighted.Turning
