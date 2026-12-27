import PairSplit

/-! The first coordinates at one satisfy the same second-order
integer recurrence for the endpoint and the intervening segment. -/
namespace Hex.Honey.Radial
open Finset Charge
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {R : Type} [CommRing R] {L W : List ℕ} {n k a b d r i j : ℕ}

theorem step_one (v : Vec ℤ) :
    (advance 1 0 (advance 1 0 v)).a=832*(advance 1 0 v).a-1024*v.a := by
  norm_num [advance,panel,amount,delta,joint]
  ring

theorem blank_step (v : Vec ℤ) (i : ℕ) : (blank 1 (i+2) v).a=
    832*(blank 1 (i+1) v).a-1024*(blank 1 i v).a := by
  rw [blank_last,blank_last,step_one]

theorem start_one (i : ℕ) : (blank (1:ℤ) i (start 1)).a=32^i*U i := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i x y =>
    rw [blank_step,x,y,U_step,pow_add,pow_succ]
    ring

theorem tip_one (i : ℕ) : (blank (1:ℤ) i (joint 1 (tip ℤ))).a=8*32^i*F (i+1) := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i x y =>
    rw [blank_step,x,y,show i+2+1=i+1+2 by omega,F_step (i+1),pow_add,pow_succ]
    ring

theorem linear_one (n : ℕ) (W : List ℕ) :
    linearTerm n (1:ℤ) W=32^n*lowScore n (code W) := by
  rw [linearTerm,lowScore,mul_sum]
  refine sum_congr rfl fun i e => ?_
  rw [start_one,start_one,loadAt,Int.cast_id]
  have b : (32:ℤ)^n=32^i*32^(n-i) := by rw [← pow_add,Nat.add_sub_of_le (in_sites.mp e)]
  rw [b]
  ring

end Hex.Honey.Radial