import TrinePattern

/-! Small hitting sets for the external marks of a clipped region.
We test every possible position and direction of the contact. -/
namespace Hex.Honey.Grow
open Finset Seat
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def stump3 (B : List Pt) (s : Seat) : List Pt :=
  B.filter fun p => decide (p≠lo s ∧ p≠hi s)

def ear3 (B : List Pt) (s : Seat) : Bool :=
  decide (lo s ∈ B ∧ hi s ∈ B) &&
    (stump3 B s).all fun p => if p=s.1 then true else skip3 p (lo s) && skip3 p (hi s)

def past3 (B : List Pt) (s : Seat) (S : List Pt) : Bool :=
  S.all fun x => (stump3 B s).all (skip3 (s.pose.map x))

def covers3 (Z : List Pt) (s : Seat) (S : List Pt) : Bool :=
  (lo s :: hi s :: S.map s.pose.map).any fun x => decide (x ∈ Z)

def inspect3 (B Z : List Pt) : Bool :=
  B.all fun p => (List.finRange 6).all fun j =>
    let s : Seat := (p,j)
    if ear3 B s=true then
      stamps3.all fun S => if past3 B s S=true then covers3 Z s S else true
    else true

def TrineBound (n : ℕ) (B : List Pt) := ∃ Z, (List.length Z)≤n ∧ inspect3 B Z=true

theorem inspection3 {B Z S : List Pt} {s : Seat}
    (h : inspect3 B Z=true) (m : s.1 ∈ B) (a : ear3 B s=true)
    (n : S ∈ stamps3) (d : past3 B s S=true) :
    ∃ x ∈ Z, x=lo s ∨ x=hi s ∨ ∃ p ∈ S, s.pose.map p=x := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp h _ m) s.2 (List.mem_finRange _)
  change (if ear3 B s=true then
    stamps3.all (fun L => if past3 B s L=true then covers3 Z s L else true) else true)=true at v
  rw [if_pos a] at v
  have w := List.all_eq_true.mp v S n
  rw [if_pos d] at w
  obtain ⟨x,y,k⟩ := List.any_eq_true.mp w
  exact ⟨x,of_decide_eq_true k,by simpa only [List.mem_cons,List.mem_map] using y⟩

end Hex.Honey.Grow
