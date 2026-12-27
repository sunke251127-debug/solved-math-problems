import Patterns.PermanentSigns
import Patterns.RecoveryZero

/-!
# The orientation bits and the three literal counts

The extra term in the left entry matters when the boundary
is present. Both the center and right entry are constant,
so Pascal's formula removes their boundary dependence.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Axis Joint Recovery

variable {c : Center}

theorem size_eq (c : Center) : total c = size c.k c.base := by
  cases hu : c.base <;> cases hv : c.start <;>
    simp [total,size,degreeShift,rowShift,hu,hv] <;> omega

theorem plain_left (s r : ℕ) :
    Space.number 0 s r 1 1 = (r-1)*(s+(r-2)+1) := by
  simp only [Space.number,mul_one,Nat.sub_zero,Nat.choose_one_right,
    Nat.choose_succ_self_right,zero_mul,add_zero]

theorem border_left (s r : ℕ) (hs : 1 ≤ s) :
    Space.number 1 s r 1 1 = (r-1)+(r-1-1)*(s+(r-2)) := by
  simp only [Space.number,mul_one,Nat.add_sub_cancel,Nat.choose_one_right,
    Nat.choose_self,one_mul]
  rw [Nat.choose_symm (k:=1) (n:=s+(r-2)) (by omega),Nat.choose_one_right]

theorem left_eq (hk : 4 ≤ c.k) : Space.left c 0 1 = left c.k c.base c.start := by
  cases hu : c.base <;> cases hv : c.start <;>
    simp only [Space.left,Space.countAt,rowShift,degreeShift,boundary,left,hu,hv]
  · change Space.number 0 (c.k-1) (c.k-1) 1 1 = (c.k-2)*(2*c.k-3)
    rw [plain_left,show c.k-1-1=c.k-2 by omega,
      show c.k-1+(c.k-1-2)+1=2*c.k-3 by omega]
  · change Space.number 1 (c.k-1) (c.k-1) 1 1 = (c.k-2)+(c.k-3)*(2*c.k-4)
    rw [border_left _ _ (by omega),show c.k-1-1-1=c.k-3 by omega,
      show c.k-1-1=c.k-2 by omega,show c.k-1+(c.k-1-2)=2*c.k-4 by omega]
  · change Space.number 1 (c.k-1) (c.k-1+1) 1 1 = (c.k-2)*(2*c.k-3)+(c.k-1)
    rw [show c.k-1+1=c.k by omega,border_left _ _ (by omega),
      show c.k-1-1=c.k-2 by omega,show c.k-1+(c.k-2)=2*c.k-3 by omega,
      Nat.add_comm (c.k-1)]
  change Space.number 0 (c.k-1+1) (c.k-1) 1 1 = (c.k-2)*(2*c.k-2)
  rw [show c.k-1+1=c.k by omega,plain_left,show c.k-1-1=c.k-2 by omega,
    show c.k+(c.k-1-2)+1=2*c.k-2 by omega]

theorem middle_eq (hp : 5 ≤ c.p) :
    Space.center c 0 1 = ways (size c.k c.base) (c.p-3) := by
  have hk := c.hk
  rw [← size_eq,total]
  have he : 1 ≤ c.k+degreeShift c+(c.k+rowShift c) := by omega
  rw [Space.center,Space.countAt,bracket_zero (Space.boundary_le c) he,
    show c.p-4+1=c.p-3 by omega]

theorem right_eq (hp : 5 ≤ c.p) :
    Space.right c 0 1 = ways (size c.k c.base+2) (c.p-3-2) := by
  rw [← size_eq,Space.right,Space.countAt,bracket_zero (Space.boundary_le c) (by omega),
    show c.k+1+degreeShift c+(c.k+1+rowShift c)=total c+2 by unfold total; omega,
    show c.p-4+1=c.p-3 by omega]

end Patterns.Weighted.Permanent
