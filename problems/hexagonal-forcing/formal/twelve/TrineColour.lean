import TrineRead
import Grid5

/-! In the five-port case the only possible ternary terminal has
the less frequent colour. -/
namespace Hex.Honey.Grow
open Finset Seat
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def thinSide (B Z : List Pt) :=
  B.all fun p => (List.finRange 6).all fun j =>
    let s : Seat := (p,j)
    if ear3 B s=true then
      if tint s.2=true then decide (lo s ∈ Z)
      else stamps3.all (fun S => !past3 B s S)
    else true

def ThinFifth (B : List Pt) :=
  inspect3 B []=true ∨ ∃ Z : List Pt, Z.length≤2 ∧ thinSide B Z=true

theorem thin_fifths : OnStock ThinFifth grid5 :=
  OnStock.cons (.inl (by decide +kernel)) (OnStock.cons (.inl (by decide +kernel))
    (OnStock.cons (.inr ⟨[(2,7),(6,2)],by decide +kernel,by decide +kernel⟩) (OnStock.nil _)))

theorem thin_rule {B Z : List Pt} {s : Seat} (t : thinSide B Z=true)
    (m : s.1 ∈ B) (e : ear3 B s=true) :
    (tint s.2=true → lo s ∈ Z) ∧
    (∀ S ∈ stamps3, past3 B s S=true → tint s.2=true) := by
  have b := List.all_eq_true.mp (List.all_eq_true.mp t s.1 m) _ (List.mem_finRange s.2)
  change (if ear3 B s=true then
    (if tint s.2=true then decide (lo s ∈ Z) else stamps3.all (fun S => !past3 B s S))
    else true)=true at b
  rw [if_pos e] at b
  by_cases c : tint s.2=true
  · rw [if_pos c] at b
    exact ⟨fun _ => of_decide_eq_true b,fun _ _ _ => c⟩
  rw [if_neg c] at b
  refine ⟨fun h => (c h).elim,fun S n g => ?_⟩
  have u := List.all_eq_true.mp b S n
  simp [g] at u

end Hex.Honey.Grow
