import Patterns.AxisFlowSevenForms

/-!
# Seven coefficient checks for width seven

The variables in each check are nonnegative distances to
the boundaries of the corresponding time range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {a b c d x t h : ℝ}

namespace Seven

set_option maxHeartbeats 1500000 in
theorem unit_left (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ unitTest (5+a+b) b := by
  refine Term.nonneg (unitTest (5+varA+varB) varB)
    (k:=120) ?_ (x:=(a,b,0,0)) ⟨ha,hb,le_rfl,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem unit_right (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ unitTest (5+a) (a+b) := by
  refine Term.nonneg (unitTest (5+varA) (varA+varB))
    (k:=120) ?_ (x:=(a,b,0,0)) ⟨ha,hb,le_rfl,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem early_left (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ earlyTest (10+2*b+a+c) b (10+c) := by
  refine Term.nonneg (earlyTest (10+2*varB+varA+varC) varB (10+varC))
    (k:=120) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem early_right (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ earlyTest (10+2*a+b+c) (a+b) (10+c) := by
  refine Term.nonneg (earlyTest (10+2*varA+varB+varC) (varA+varB) (10+varC))
    (k:=120) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem middle_left (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ middleTest (5+a) (a+b) (10+c) := by
  refine Term.nonneg (middleTest (5+varA) (varA+varB) (10+varC))
    (k:=120) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem middle_right (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ middleTest (5+b+a) b (6+a+c) := by
  refine Term.nonneg (middleTest (5+varB+varA) varB (6+varA+varC))
    (k:=120) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem late_check (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ lateTest (5+8*a) (9*a+b) (10+c) := by
  refine Term.nonneg (lateTest (5+8*varA) (9*varA+varB) (10+varC))
    (k:=120) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

end Seven

end Patterns.Weighted.AxisFlow
