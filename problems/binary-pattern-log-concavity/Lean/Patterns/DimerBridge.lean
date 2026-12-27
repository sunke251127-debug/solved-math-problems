import Patterns.DimerExpansion
import Patterns.WeightedBridge

/-! The expansion gives the original shifted binomial rows
including zero coefficients. Specialising the number of legs recovers all
four literal word families. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} (m : Model Z) (p s : ℕ)

theorem track_at (r a n : ℕ) :
    track m p r s (n+1-a)=row m p s n r a := by
  rw [row_shift]
  split
  next h => rw [show n+1-a=n-a+1 by omega,track]
  next h => rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ a),track]

theorem tiled_track (r : ℕ) :
    polynomial m p r ⊛ parts unitPart (s+1)=track m p r s := by
  have hb : parts unitPart (s+1)=track m p 0 s := by
    funext n
    cases n with
    | zero => rw [(free_leg s).2.zero,track]
    | succ n => simp [unit_choose,track,row,shifted]
  have hu (i n : ℕ) : (capped p ⊛ track m p i s) (n+1)=
      ∑ a ∈ range p, row m p s n i (0+a+1) := by
    rw [bounded_sum p _ (by rfl),Nat.add_sub_cancel]
    refine sum_congr rfl fun a _ => ?_
    rw [← track_at,show n+1-(0+a+1)=n-a by omega]
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => rw [polynomial,Length.comm,identity_right,hb]
    | 1 =>
      rw [polynomial,Length.add_left,scale_product,Length.comm (parts unitPart 0),
        identity_right,hb]
      funext n
      cases n with
      | zero => simp [convolve,track]
      | succ n =>
        rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu,track,track,row]
        rfl
    | r+2 =>
      rw [polynomial,Length.add_left,scale_product,Length.assoc,Length.assoc,
        ih (r+1) (by omega),ih r (by omega),point_shift p (by rfl)]
      funext n
      cases n with
      | zero => simp [convolve,track,delay]
      | succ n =>
        rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu,delay,track_at,track,row,zero_add]

theorem tiles_at (c r : ℕ) (hs : c+r=s+1) (n : ℕ) :
    tiles m p c r (n+1)=row m p s n r 0 := by
  rw [expansion,hs,tiled_track,track]

def legs (w : Family Z) := 1+w.model.degreeShift-w.model.rowShift

theorem word_slots (w : Family Z) (k : ℕ) :
    legs w+(k+w.model.rowShift)=k+w.model.degreeShift+1 := by
  simp only [legs,Family.model]
  split_ifs <;> omega

theorem words (w : Family Z) (n k : ℕ) (hn : 1 ≤ n) :
    w.words n k=tiles w.model (w.a+w.b) (legs w) (k+w.model.rowShift) (n-w.offset+1) := by
  have ho : w.offset ≤ n := by unfold Family.offset; split <;> omega
  rw [tiles_at _ _ _ _ _ (word_slots w k),w.words_eq_entry n k hn,entry,
    row_shift _ _ _ _ _ w.offset,if_pos ho]

end Patterns.Weighted.Dimer
