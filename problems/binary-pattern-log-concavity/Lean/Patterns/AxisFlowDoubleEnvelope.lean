import Patterns.AxisFlowDoubleAffine

/-!
# The two affine bounds

The intercepts cover the first two rows of the
induction. Their slopes in the excess leave room
for the shift of either one or two sites.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

def doubleLow (e : ℝ) (s r j : ℕ) := (s:ℝ)+e*r-100000-2*j

def doubleHigh (e : ℝ) (s r j : ℕ) := (s:ℝ)+e*r+100000+2*j

def doubleBox (z t e : ℝ) (s r j : ℕ) : Prop :=
  (1-1/1000000000)*doubleScale t e r*doubleLow e s r j^j ≤ doubleMass s r j z ∧
  doubleMass s r j z ≤ (1+1/1000000000)*doubleScale t e r*doubleHigh e s r j^j

theorem DoubleRoot.low_pos (h : DoubleRoot z t e) (hs : 1000000 ≤ s)
    (hj : j ≤ 100004) (r : ℕ) : 0 ≤ doubleLow e s r j := by
  have hs' : (1000000:ℝ) ≤ s := by exact_mod_cast hs
  have hj' : (j:ℝ) ≤ 100004 := by exact_mod_cast hj
  unfold doubleLow
  linarith only [hs',hj',mul_nonneg h.pos.le (Nat.cast_nonneg (α:=ℝ) r)]

theorem DoubleRoot.high_pos (h : DoubleRoot z t e) (s r j : ℕ) :
    0 ≤ doubleHigh e s r j := by
  have he := h.pos
  unfold doubleHigh
  positivity

theorem DoubleRoot.seed (h : DoubleRoot z t e) (hs : 1000000 ≤ s) (hj : j ≤ 100004)
    (hr : 50000 ≤ r) (hu : r ≤ 50001) : doubleBox z t e s r j := by
  obtain ⟨ha,hb⟩ := h.zero_bounds hr
  obtain ⟨hl,hh⟩ := double_bounds h.nonneg s r j
  have ht : (r:ℝ) ≤ 50001 := by exact_mod_cast hu
  have hd : doubleLow e s r j ≤ s := by
    unfold doubleLow
    linarith only [ht,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) r) h.unit,
      Nat.cast_nonneg (α:=ℝ) j]
  have he : (s:ℝ)+r+j ≤ doubleHigh e s r j := by
    unfold doubleHigh
    linarith only [ht,mul_nonneg h.pos.le (Nat.cast_nonneg (α:=ℝ) r),Nat.cast_nonneg (α:=ℝ) j]
  constructor
  · exact (mul_le_mul ha (pow_le_pow_left₀ (h.low_pos hs hj r) hd _) (pow_nonneg
      (h.low_pos hs hj r) _) (pol_pos h.nonneg r).le).trans hl
  exact hh.trans (mul_le_mul hb (pow_le_pow_left₀ (by positivity) he _) (by positivity)
    ((pol_pos h.nonneg r).le.trans hb))

end Patterns.Weighted.AxisFlow
