import Patterns.AxisFlowBroadPower
import Patterns.AxisFlowMarkFree

/-!
# Tracking the phase of the free geometric factor

Restore the mean rotation after applying the
centered control. Both pieces contribute quadratically
to the real error.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisPressure MeasureTheory Finset

variable {m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem broad_rotation (x t : ℝ) :
    phaseGeo x t*phaseUnit ((1+Density.geom x)*t)=phaseFree x t := by
  rw [phaseGeo,mul_assoc,← phase_join,neg_mul,neg_add_cancel]
  simp [phaseUnit]

theorem broad_free_near (hx : 0 < x) (hh : x < 1) (hw : 1+Density.geom x ≤ (m:ℝ))
    (ht : 0 ≤ t) : BroadNear (phaseFree x t) ((m:ℝ)*t) (((m:ℝ)*t)^2) := by
  have hg := Density.geom_pos hx hh
  have hv := broad_geometric hx hh hw ht
  have hm := mul_le_mul_of_nonneg_right hw ht
  have hs := mark_free_step hx hh t
  rw [abs_of_nonneg ht] at hs
  refine ⟨hs.trans hm,?_⟩
  have hp : |(1+Density.geom x)*t| ≤ (m:ℝ)*t := by rwa [abs_of_nonneg (by positivity)]
  have hn := (BroadNear.rotate hv.diff hp).2
  rw [broad_rotation] at hn
  linarith only [hn,hv.small]

theorem BroadNear.pow (h : BroadNear X d (d^2)) (hn : ‖X‖ ≤ 1) (n : ℕ) :
    BroadNear (X^n) ((n:ℝ)*d) ((n:ℝ)*((n:ℝ)+1)/2*d^2) := by
  induction n with
  | zero => simp [BroadNear]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    exact (ih.mul h hn).weaken (le_of_eq (by ring)) (le_of_eq (by ring))

theorem BroadNear.cube (h : BroadNear X d (d^2)) (hd : 0 ≤ d)
    (hn : ‖X‖ ≤ 1) (hl : n ≤ 3) :
    BroadNear (X^n) (3*d) (6*d^2) := by
  have hv : (n:ℝ) ≤ 3 := by exact_mod_cast hl
  apply (h.pow hn n).weaken (mul_le_mul_of_nonneg_right hv hd)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
  linarith only [hv,pow_le_pow_left₀ (Nat.cast_nonneg n) hv 2]

end Patterns.Weighted.AxisFlow
