import Patterns.ChampionIntercept
import Patterns.PermanentSharp

/-!
# Connecting the line to all original words

At a listed length the unused length in the left constant
coefficient is exactly p-1. The one-binomial formula still
applies at this last value below p.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Axis Joint Permanent Recovery

variable {P K : ℕ} {c : Center} {z : ℝ}

theorem constant_left (h : Listed P K c) :
    c.row 0 (c.k-1) = (ways (size c.k c.base-2) (P-3+2):ℝ) := by
  let s := c.k-1+degreeShift c
  let r := c.k-1+rowShift c
  have hk := h.scores.1
  have hp := h.strip.wide
  have hw := h.width
  have hs : 1 ≤ s := by unfold s; omega
  have hr : 1 ≤ r := by unfold r; omega
  have ht : s+r=size c.k c.base-2 := by
    rw [← size_eq]
    unfold s r total
    omega
  have hn : c.n=s+r+(c.p-2)*0+(P-3+2) := by
    rw [h.length,mul_zero,add_zero]
    unfold s r at ht ⊢
    omega
  have he : Space.coeff c (c.k-1) 0 =
      (Space.number (boundary c) s r 0 (P-3+2):ℝ) := by
    rw [Space.number_cast]
    exact Space.edge (by omega : 2 ≤ c.p) (Space.boundary_le c) hs hr (by omega)
      (by omega) hn
  have hl : Space.atMost c (c.k-1) 1 := h.strip.left.1
  rw [linear hl le_rfl,zero_mul,add_zero,he,bracket_zero (Space.boundary_le c)
    (by omega : 1 ≤ s+r),ht]

theorem intercept (h : Listed P K c) :
    c.gap 0 = initial P c.k c.base := by
  have hk := h.scores.1
  have hp := h.strip.wide
  have hw := h.width
  have ht : 2 ≤ size c.k c.base := by unfold size; split <;> omega
  rw [Center.gap,initial,constant_left h,fixed h.strip.center.1.bound le_rfl,
    fixed h.strip.right.1 le_rfl,h.strip.center.2,h.strip.right.2,middle_eq hp,right_eq hp,hw,
    loss ht (by omega : 2 ≤ P-3)]

theorem literal (h : Listed P K c) (hz : 0 ≤ z) :
    c.gap z = value P c.k c.base c.start z := by
  rw [h.line hz,intercept h,value_eq,Permanent.rate]

theorem checked_comparisons (h : Slope.Exceptional P K) :
    verify (test P K) = true := by
  rcases h with (⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)
  · exact comparisons.1
  · exact comparisons.2.1
  · exact comparisons.2.2.1
  · exact comparisons.2.2.2.1
  · exact comparisons.2.2.2.2.1
  exact comparisons.2.2.2.2.2

theorem replaced (h : Listed P K c) (hz : 200 ≤ z)
    (hn : ¬(c.base=false ∧ c.start=false ∧ c.k=pick P K c.k)) :
    value P (pick P K c.k) false false z < c.gap z := by
  rw [literal h (by linarith)]
  exact smaller (dominates_of (checked_comparisons h.parameters)
    h.retained h.scores.2 h.score hn) hz

end Patterns.Weighted.Champion
