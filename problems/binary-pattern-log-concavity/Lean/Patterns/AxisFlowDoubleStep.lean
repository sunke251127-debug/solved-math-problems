import Patterns.AxisFlowDoubleEnvelope

/-!
# Propagation through the exact recurrence

The same two scale identities suffice on both sides.
The zero column is handled directly, without estimating
its value by a power of a perturbed rate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

theorem DoubleRoot.advance (h : DoubleRoot z t e) (hs : 1000000 ≤ s)
    (hj : j+1 ≤ 100004) (h₀ : doubleBox z t e s r (j+1))
    (h₁ : doubleBox z t e s (r+1) (j+1)) (h₂ : doubleBox z t e s (r+1) j) :
    doubleBox z t e s (r+2) (j+1) := by
  obtain ⟨ha,hb⟩ := h.identities r
  have hA := (h.scale (r+1)).le
  have hB := mul_nonneg h.nonneg (h.scale r).le
  have hn : 0 ≤ (j:ℝ)+1 := by positivity
  have hl := double_sub hA hB h.pos hb
    (x:=doubleLow e s r (j+1)) (y:=doubleLow e s (r+1) (j+1))
    (u:=doubleLow e s (r+2) (j+1)) (v:=doubleLow e s (r+1) j)
    (by unfold doubleLow; push_cast; ring) (by unfold doubleLow; push_cast; ring)
    (h.low_pos hs hj _) (by unfold doubleLow; push_cast; linarith only [h.unit]) j
  have hu := double_super hA hB h.pos hb
    (x:=doubleHigh e s r (j+1)) (y:=doubleHigh e s (r+1) (j+1))
    (u:=doubleHigh e s (r+2) (j+1)) (v:=doubleHigh e s (r+1) j)
    (by unfold doubleHigh; push_cast; ring) (by unfold doubleHigh; push_cast; ring)
    (h.high_pos _ _ _) (by unfold doubleHigh; push_cast; linarith only [h.unit]) j
  rw [← ha] at hl hu
  rw [doubleBox,double_step]
  constructor
  · apply le_trans _ (add_le_add (add_le_add h₁.1 (mul_le_mul_of_nonneg_left h₂.1 hn))
      (mul_le_mul_of_nonneg_left h₀.1 h.nonneg))
    have hk := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1-1/1000000000)
    linarith only [hk]
  apply (add_le_add (add_le_add h₁.2 (mul_le_mul_of_nonneg_left h₂.2 hn))
    (mul_le_mul_of_nonneg_left h₀.2 h.nonneg)).trans
  have hk := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1+1/1000000000)
  linarith only [hk]

end Patterns.Weighted.AxisFlow
