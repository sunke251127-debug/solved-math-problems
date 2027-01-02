import Patterns.AxisFlowBiFive

/-!
# The exceptional layer in degree seven

The two positive shifts dominate the two negative shifts away from
the center. In the adjacent sum three pairs remain.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def seven : Series := delta 7+joint^3*delta 1

def atSeven (m i : ℕ) : ℝ :=
  stride m 0 i-stride m 7 i+(stride m 3 i-stride m 4 i)

theorem good_seven : Good seven :=
  (good_delta 7).add (Good.left (stable_joint.pow 3) (good_delta 1))

theorem entry_seven (m i j : ℕ) : entry (seven*jump^m) i j =
    if i+j=2*(m+2)+3 then atSeven m i else 0 := by
  have ha := entry_pair_pow 3 1 m i j
  norm_num at ha
  rw [seven,add_mul,entry_add,entry_delta_pow,ha,show 2*(m+2)+3=7+2*m by omega]
  unfold atSeven
  split <;> ring

theorem seven_away (m i : ℕ) (hi : i ≤ m+2) : 0 ≤ atSeven m i := by
  unfold atSeven
  linarith only [stride_le m i (a:=0) (b:=4) (by decide) (by decide) (by omega),
    stride_le m i (a:=3) (b:=7) (by decide) (by decide) (by omega)]

theorem seven_pair (m i : ℕ) (hi : i ≤ m+2) : 0 ≤ atSeven m i+atSeven m (i+1) := by
  unfold atSeven
  rw [← stride_next m 0 i,← stride_next m 3 i,← stride_next m 4 i,← stride_next m 7 i]
  linarith only [stride_le m (i+1) (a:=0) (b:=8) (by decide) (by decide) (by omega),
    stride_le m (i+1) (a:=1) (b:=7) (by decide) (by decide) (by omega),
    stride_le m (i+1) (a:=3) (b:=5) (by decide) (by decide) (by omega)]

theorem run_seven : Run seven := by
  refine closed_weak.pure ?_
  intro m
  exact weak_of_layer (m+2) (good_seven.skew_power m) (entry_seven m)
    (seven_away m) (seven_pair m (m+2) le_rfl)

end Bi

end Patterns.Weighted.AxisFlow
