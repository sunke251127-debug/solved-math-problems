import ClearSeats
import GridAxis

/-! Local obstruction on one of the three axes. Each mark uses
either two indices of an extra contact or one index on a fixed line. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X : Stock} {s : Seat} {K : List Mark} {B : List Pt} {o : Pt}

def rayCode (B : List Pt) (o : Pt) (s : Seat) (Z : List Pt) : Mark → Bool
  | .block i j => bump (without B (Seat.cap s)) (turned s Z) i j
  | .save i =>
    match (turned s Z)[i]? with
    | some x => decide (OnRay (x-o))
    | none => false

def RayBlock (B : List Pt) (o : Pt) (s : Seat) (X : Stock) : Prop :=
  ∀ Z ∈ X, Apart (B.toFinset \ (Seat.cap s).toFinset) (turned s Z).toFinset →
    ∃ x ∈ (turned s Z).toFinset, OnRay (x-o)

theorem rayBlock_of_review (m : review (rayCode B o s) X K=true) :
    RayBlock B o s X := by
  intro Z w a
  obtain ⟨t,u⟩ := reviewed m w
  cases t with
  | block i j =>
    refine (bumped (X:=without B (Seat.cap s)) (Y:=turned s Z) (i:=i) (j:=j) u ?_).elim
    rw [without_set]
    exact a
  | save i =>
    rw [rayCode] at u
    split at u
    next y v =>
      exact ⟨y,List.mem_toFinset.mpr (List.mem_of_getElem? v),of_decide_eq_true u⟩
    contradiction

end Hex.Honey.Grow
