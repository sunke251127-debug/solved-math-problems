import RayWings
import HubShapes

/-! One marked point suffices if its image under either mirror coincides with it or lies one step away. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {X : Stock} {s : Seat} {K : List Mark} {B : List Pt}

def NearAxis (z : Pt) := z.1+z.2=0 ∨ (z.1-z.2≤1 ∧ z.2-z.1≤1)
instance (z : Pt) : Decidable (NearAxis z) := by unfold NearAxis; infer_instance

def hubCode (B : List Pt) (s : Seat) (Z : List Pt) : Mark → Bool
  | .block i j => bump (without B (Seat.cap s)) (turned s Z) i j
  | .save i =>
    match (turned s Z)[i]? with
    | some x => decide (NearAxis x)
    | none => false

def HubBlock (B : List Pt) (s : Seat) (X : Stock) : Prop :=
  ∀ Z ∈ X, Apart (B.toFinset \ (Seat.cap s).toFinset) (turned s Z).toFinset →
    ∃ x ∈ (turned s Z).toFinset, NearAxis x

theorem hubBlock_of_review (m : review (hubCode B s) X K=true) :
    HubBlock B s X := by
  intro Z w a
  obtain ⟨t,u⟩ := reviewed m w
  cases t with
  | block i j =>
    refine (bumped (X:=without B (Seat.cap s)) (Y:=turned s Z) (i:=i) (j:=j) u ?_).elim
    rw [without_set]
    exact a
  | save i =>
    rw [hubCode] at u
    split at u
    next y v =>
      exact ⟨y,List.mem_toFinset.mpr (List.mem_of_getElem? v),of_decide_eq_true u⟩
    contradiction

end Hex.Honey.Grow
