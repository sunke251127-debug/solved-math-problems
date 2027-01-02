import Patterns.AxisFlowBiStride

/-!
# The exceptional layer in degree five

At separation at least three, four comparisons within the two
parity classes suffice. In the adjacent sum the three inner offsets cancel.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def five : Series := 2*delta 5+joint*delta 3-joint^2*delta 1

def atFive (m i : ℕ) : ℝ :=
  2*(stride m 0 i-stride m 5 i)+(stride m 1 i-stride m 4 i)-
    (stride m 2 i-stride m 3 i)

theorem skew_five : Skew five := by
  have h := (Good.left stable_two (good_delta 5)).add (Good.left stable_joint (good_delta 3))
  exact Skew.sub h.skew (Good.left (stable_joint.pow 2) (good_delta 1)).skew

theorem entry_five (m i j : ℕ) : entry (five*jump^m) i j =
    if i+j=2*(m+1)+3 then atFive m i else 0 := by
  have ha := entry_pair_pow 1 3 m i j
  have hb := entry_pair_pow 2 1 m i j
  norm_num at ha hb
  rw [five,two_mul,sub_mul,add_mul,add_mul,entry_sub,entry_add,entry_add,
      entry_delta_pow,ha,hb,
      show 2*(m+1)+3=5+2*m by omega]
  unfold atFive
  split <;> ring

theorem five_away (m i : ℕ) (hi : i ≤ m+1) : 0 ≤ atFive m i := by
  unfold atFive
  linarith only [stride_le m i (a:=0) (b:=2) (by decide) (by decide) (by omega),
    stride_le m i (a:=0) (b:=4) (by decide) (by decide) (by omega),
    stride_le m i (a:=1) (b:=5) (by decide) (by decide) (by omega),
    stride_le m i (a:=3) (b:=5) (by decide) (by decide) (by omega)]

theorem five_pair (m i : ℕ) (hi : i ≤ m+1) : 0 ≤ atFive m i+atFive m (i+1) := by
  unfold atFive
  rw [← stride_next m 0 i,← stride_next m 1 i,← stride_next m 2 i,
    ← stride_next m 3 i,← stride_next m 4 i,← stride_next m 5 i]
  linarith only [stride_le m (i+1) (a:=0) (b:=6) (by decide) (by decide) (by omega),
    stride_le m (i+1) (a:=1) (b:=5) (by decide) (by decide) (by omega)]

theorem run_five : Run five := by
  refine closed_weak.pure ?_
  intro m
  exact weak_of_layer (m+1) (skew_five.power m) (entry_five m)
    (five_away m) (five_pair m (m+1) le_rfl)

end Bi

end Patterns.Weighted.AxisFlow
