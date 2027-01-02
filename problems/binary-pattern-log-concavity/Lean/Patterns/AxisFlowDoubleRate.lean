import Patterns.AxisFlowDoubleBound
import Patterns.AxisFlowTripleGap

/-!
# A single rate at all three row indices

The rate is fixed by the central index k. The
intervals allow a one-site boundary change, as
well as both neighboring rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

def doubleRate (k : ℕ) (e : ℝ) := (k:ℝ)+e*k+500000

def doubleTarget (t e : ℝ) (k r j : ℕ) :=
  doubleScale t e r*poissonTerm (doubleRate k e) j

theorem DoubleRoot.rate (h : DoubleRoot z t e) (k : ℕ) : (k:ℝ) ≤ doubleRate k e := by
  unfold doubleRate
  linarith only [mul_nonneg h.pos.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem DoubleRoot.target (h : DoubleRoot z t e) (k r j : ℕ) :
    0 ≤ doubleTarget t e k r j := by
  have hs := (Nat.cast_nonneg (α:=ℝ) k).trans (h.rate k)
  exact mul_nonneg (h.scale _).le (by unfold poissonTerm; positivity)

theorem DoubleRoot.rate_bounds (h : DoubleRoot z t e) (hk : 1000000000000000000 ≤ k)
    (hs : k-3 ≤ s) (hs' : s ≤ k+3) (hr : k-3 ≤ r) (hr' : r ≤ k+3) (hj : j ≤ 100004) :
    (1-1/1000000000000)*doubleRate k e ≤ doubleLow e s r j ∧
    doubleHigh e s r j ≤ doubleRate k e := by
  have ha : (k:ℝ) ≤ s+3 := by exact_mod_cast (show k ≤ s+3 by omega)
  have hb : (s:ℝ) ≤ k+3 := by exact_mod_cast hs'
  have hc : (k:ℝ) ≤ r+3 := by exact_mod_cast (show k ≤ r+3 by omega)
  have hd : (r:ℝ) ≤ k+3 := by exact_mod_cast hr'
  have ht : (j:ℝ) ≤ 100004 := by exact_mod_cast hj
  have hl : (1000000000000000000:ℝ) ≤ doubleRate k e :=
    (by exact_mod_cast hk : (1000000000000000000:ℝ) ≤ k).trans (h.rate k)
  unfold doubleLow doubleHigh doubleRate at *
  constructor
  · linarith only [hl,ha,ht,h.unit,mul_le_mul_of_nonneg_left hc h.pos.le]
  linarith only [hb,ht,h.unit,mul_le_mul_of_nonneg_left hd h.pos.le]

end Patterns.Weighted.AxisFlow
