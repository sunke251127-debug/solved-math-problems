import StripAlgebra
import FoldedPath

/-! A pair of consecutive regions moves one step. The last
region bears only one port, so it uses a separate identity. -/
namespace Hex.Honey.Charge
open Polynomial Frontier Mode
local notation "X₀" => (X : ℕ[X])

open World
variable {L : List Bool} {l r d j : ℕ} {v : Vec ℕ[X]}

theorem move_inside (h : L ≠ []) (m : Bool) (w : Strip ℕ[X]) (j : ℕ) :
    payRest (false::m::L) true (meter w j)=
      payRest L true (meter (relay (if m then eightP else sixP) X₀ w) j) := by
  cases L with
  | nil => contradiction
  | cons b L =>
    rw [payRest,payRest,four_packets,fold_inside,Bool.not_true,Bool.not_false]
    cases m
    · rw [six_packets,fold_inside];rfl
    rw [eight_packets,fold_inside];rfl

theorem move_last (m : Bool) (w : Strip ℕ[X]) (j : ℕ) :
    payRest [false,m] true (meter w j)=
      (shut X₀ (relay (if m then eightP else sixP) X₀ w)).coeff j := by
  rw [payRest,payRest,four_packets,fold_inside,Bool.not_true]
  cases m
  · rw [six_end,fold_final,six_right,shut_bill];rfl
  rw [eight_end,fold_final,eight_right,shut_bill];rfl

theorem plain_first (d : ℕ) (v : Vec ℕ[X]) (j : ℕ) (h : L ≠ []) (l : ℕ) :
    payRest (List.replicate (2*l) false ++ L) true (meter (emit d v X₀) j)=
      payRest L true (meter (emit (d+4*l) (travel X₀ v l) X₀) j) := by
  induction l generalizing L with
  | zero => simp [travel]
  | succ l ih =>
    have g : [false,false]++L ≠ [] := by simp
    rw [show 2*(l+1)=2*l+2 by omega,List.replicate_add,List.append_assoc]
    have y := ih (L:=[false,false]++L) g
    rw [show List.replicate 2 false=[false,false] by rfl,y,List.cons_append,
      List.cons_append,List.nil_append,move_inside h,if_neg Bool.false_ne_true,
      regular_step,travel,show d+4*(l+1)=d+4*l+4 by omega]

theorem plain_finish (d : ℕ) (v : Vec ℕ[X]) (j l : ℕ) :
    payRest (List.replicate (2*(l+1)) false) true (meter (emit d v X₀) j)=
      (X₀^(d+4*(l+1)+1)*finish (travel X₀ v (l+1)) X₀).coeff j := by
  rw [show 2*(l+1)=2*l+2 by omega,List.replicate_add,plain_first d v j (by decide),
    show List.replicate 2 false=[false,false] by rfl,move_last,if_neg Bool.false_ne_true,
    regular_step,close_emit,travel,show d+4*(l+1)=d+4*l+4 by omega]

end Hex.Honey.Charge
