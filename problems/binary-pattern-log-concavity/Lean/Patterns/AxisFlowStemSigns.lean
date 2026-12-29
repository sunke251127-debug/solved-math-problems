import Patterns.AxisFlowStemTest

/-!
# Five coefficient checks for the width-one comparison

Two substitutions handle even rows. For odd rows with
the larger degree, the first unused position is checked
separately. All five signs are checked in the kernel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Packed

variable {a b c d : ℝ}

namespace Stem

set_option maxHeartbeats 900000 in
theorem even_first (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ evenTest (a+1) (2*(a+1)+1) (b+1) (c+1) := by
  refine Term.nonneg (evenTest (varA+1) (2*(varA+1)+1) (varB+1) (varC+1))
    (k:=64) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 900000 in
theorem even_second (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ evenTest (a+1) (2*(a+1)+2) (b+1) (c+1) := by
  refine Term.nonneg (evenTest (varA+1) (2*(varA+1)+2) (varB+1) (varC+1))
    (k:=64) ?_ (x:=(a,b,c,0)) ⟨ha,hb,hc,le_rfl⟩
  decide +kernel

set_option maxHeartbeats 900000 in
theorem odd_short (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ oddTest (a+2) (2*(a+2)+1) (b+1) (2*d+9*c) (2*d+2*c) := by
  refine Term.nonneg (oddTest (varA+2) (2*(varA+2)+1) (varB+1) (2*varD+9*varC) (2*varD+2*varC))
    (k:=64) ?_ (x:=(a,b,c,d)) ⟨ha,hb,hc,hd⟩
  decide +kernel

set_option maxHeartbeats 900000 in
theorem odd_edge (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ oddTest (a+2) (2*(a+2)+2) 1 (2*d+9*c) (2*d+2*c) := by
  refine Term.nonneg (oddTest (varA+2) (2*(varA+2)+2) 1 (2*varD+9*varC) (2*varD+2*varC))
    (k:=64) ?_ (x:=(a,0,c,d)) ⟨ha,le_rfl,hc,hd⟩
  decide +kernel

set_option maxHeartbeats 900000 in
theorem odd_long (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ oddTest (a+2) (2*(a+2)+2) (b+2) (2*d+9*c) (2*d+2*c) := by
  refine Term.nonneg (oddTest (varA+2) (2*(varA+2)+2) (varB+2) (2*varD+9*varC) (2*varD+2*varC))
    (k:=64) ?_ (x:=(a,b,c,d)) ⟨ha,hb,hc,hd⟩
  decide +kernel

end Stem

end Patterns.Weighted.AxisFlow
