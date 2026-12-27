import Patterns.PermanentRate
import Patterns.PermanentReduce

/-!
# The list is exact and every slope inequality is strict

The parameters, the two orientation bits and the actual score
determine the length. The split of p into the two run excesses
is completely unrestricted.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Recovery

variable {c : Center} {P K : ℕ}

structure Listed (P K : ℕ) (c : Center) : Prop where
  parameters : Slope.Exceptional P K
  width : c.p=P
  retained : K ≤ c.k
  length : c.n=size c.k c.base+(P-3)
  score : marked P K c.k c.base c.start = true

theorem checked_signs (hs : Slope.Exceptional P K) :
    verify (sign P K (firstOddAtLeast K)) = true := by
  rcases hs with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
  · exact signs.1
  · exact signs.2.1
  · exact signs.2.2.1
  · exact signs.2.2.2.1
  · exact signs.2.2.2.2.1
  exact signs.2.2.2.2.2

theorem Listed.fits (h : Listed P K c) : c.fits P K := ⟨h.width.ge,h.retained⟩

theorem Listed.scores (h : Listed P K c) : 4 ≤ c.k ∧ c.k < 15 := by
  obtain ⟨_,_,hl,hu,_,_⟩ := bounds h.parameters
  refine ⟨hl.trans h.retained,?_⟩
  have he := h.score
  unfold marked at he
  split_ifs at he <;> simp only [decide_eq_true_eq,Bool.false_eq_true] at he <;> omega

theorem Listed.strip (h : Listed P K c) : Space.Strip c 0 1 := by
  have hp := (bounds h.parameters).1.trans h.width.ge
  have hk := h.scores.1
  refine ⟨hp,by omega,le_rfl,by omega,?_⟩
  rw [h.length,← size_eq,total,h.width,mul_zero,add_zero]
  omega

theorem Listed.fast (h : Listed P K c) :
    Ray.rate P (firstOddAtLeast K) < Space.speed c 1 0 0 := by
  rw [speed h.strip h.scores.1,h.width]
  exact above ((by decide : 1 ≤ 5).trans (bounds h.parameters).1)
    (checked_signs h.parameters) h.retained h.scores.2 h.score

theorem Listed.definite (h : Listed P K c) : Space.definite P K c := by
  have hp := (by decide : 1 ≤ 5).trans (bounds h.parameters).1
  exact ⟨0,1,h.strip,(h.strip.lt hp K).mp h.fast⟩

theorem of_possible (hc : c.fits P K) (hj : firstOddAtLeast K ≤ P)
    (he : Space.possible P K c) : Listed P K c := by
  have hs := exceptional hc hj he
  have hp := (by decide : 1 ≤ 5).trans (bounds hs).1
  have hk := (bounds hs).2.2.1.trans hc.2
  obtain ⟨v,hv,hl⟩ := positive_impossible hc hj he
  have h := hv.side
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · exact (hl.not_gt (smaller hv hc hj hk)).elim
  obtain ⟨hw,hi⟩ := restrict hv hc hs hl
  refine ⟨hs,hw,hc.2,?_,?_⟩
  · have hu := hv.wide
    rw [hv.length,mul_zero,add_zero,← size_eq,total]
    omega
  by_contra hm
  have hu := (hv.le hp K).mpr hl
  change Ray.rate P (firstOddAtLeast K) ≤ Space.speed c 1 0 0 at hu
  rw [speed hv hk,hw] at hu
  exact hu.not_gt (below hp (checked_signs hs) hc.2 hi hm)

theorem possible_iff (hc : c.fits P K) (hj : firstOddAtLeast K ≤ P) :
    Space.possible P K c ↔ Listed P K c := by
  refine ⟨of_possible hc hj,fun h => ?_⟩
  obtain ⟨m,v,hs,he⟩ := h.definite
  exact ⟨m,v,hs,he.le⟩

end Patterns.Weighted.Permanent
