import Patterns.AxisFlowPrefixSum

/-!
# Reindexing a fixed dimer coefficient by the slack

For each ordinary step subtract its mandatory first unit.
The remaining delays are bounded coordinates. All unused
positions contribute unrestricted coordinates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p q s t u v n i j k a b d : ℕ} {f g : Coeffs} {L U : ℝ}

local infixr:67 " ⊛ " => convolve

theorem walk_boxes (p : ℕ) (h : n=a+s+q+t) :
    Space.walk p s n q a = boxes p s q t := by
  induction q generalizing a t with
  | zero =>
    rw [Space.walk,shifted,if_pos (by omega : a ≤ n),show n-a=s+t by omega,boxes]
  | succ q ih =>
    rw [Space.walk,boxes,gate_eval]
    apply sum_congr rfl
    intro i _
    split
    · apply ih
      omega
    · exact Space.below (by omega) p

theorem core_boxes (h : n=b+i*p+s+(a-2*i)+t) :
    Space.core p s n a i b =
    ((a-i).choose i:ℝ)*boxes p s (a-2*i) t := by
  rw [Space.core,walk_boxes p h]

theorem boxes_near (h : t < p) : boxes p s q t = ((s+q+t).choose (s+q):ℝ) := by
  have hh := walk_boxes p (n:=s+q+t) (a:=0) (s:=s) (q:=q) (t:=t) (by omega)
  rw [Space.near (by omega),shifted,if_pos (Nat.zero_le _),Nat.sub_zero] at hh
  exact hh.symm

theorem boxes_zero (hp : 1 ≤ p) (s q : ℕ) : boxes p s q 0 = 1 := by
  simp [boxes_near (show 0 < p from hp)]

theorem boxes_next (p s q t : ℕ) :
    boxes p (s+1) q (t+1) = boxes p (s+1) q t + boxes p s q (t+1) := by
  rw [boxes_sum,prefix_eval,prefix_eval,sum_range_succ]

theorem boxes_gate_le (p s q t : ℕ) :
    boxes p s (q+1) t ≤ boxes p (s+1) q t := by
  rw [boxes_cut]
  apply sub_le_self
  split
  · exact boxes_nn _ _ _ _
  · exact le_rfl

theorem boxes_times (p s q t : ℕ) :
    boxes p s (q+1) t ≤ p * boxes p s q t := by
  rw [boxes,gate_eval]
  calc
    _ ≤ ∑ _i ∈ range p, boxes p s q t := by
      apply sum_le_sum
      intro i _
      split
      · exact boxes_increasing p s q (Nat.sub_le t i)
      · exact boxes_nn _ _ _ _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end Patterns.Weighted.AxisFlow
