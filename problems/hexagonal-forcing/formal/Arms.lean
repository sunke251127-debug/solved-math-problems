import Mathlib.Tactic.Abel
import ReverseMaps
import Bank3T
import Bank35T

/-! Pure strings factor into two types of large unit and a fixed
connector. Normalizing at the right end turns reversal into an
anti-homomorphism. -/
namespace Hex.Honey.Charge
open Finset Series

def basic : Atlas 0 := ⟨heads0,inserts⟩
def bit (x : Bool) : Fin (seeds 0) := if x then ⟨1,by decide⟩ else ⟨0,by decide⟩
def port (b x : Bool) : Fin 6 :=
  if b then if x then 5 else 4 else if x then 3 else 2

def toggle (b x : Bool) := if b then x else !x

theorem bit_inj : Function.Injective bit := by
  intro x y
  cases x <;> cases y <;> decide

theorem port_inj (b : Bool) : Function.Injective (port b) := by
  intro x y
  cases b <;> cases x <;> cases y <;> decide

theorem port_iff (b : Bool) (j : Fin 6) : pureTag j b ↔ ∃ x, j=port b x := by
  revert b j
  decide

structure Arm where
  step : Pt
  body : Finset Pt

theorem Arm.by_parts {A B : Arm} (h : A.step=B.step ∧ A.body=B.body) : A=B := by
  cases A; cases B; simp_all

def Arm.place (A B : Arm) : Arm :=
  ⟨A.step+B.step, A.body ∪ B.body.image (· - A.step)⟩

def Arm.flip (b : Bool) (A : Arm) : Arm :=
  ⟨-spin b A.step,A.body.image (turn b (spin b A.step))⟩

theorem Arm.place_assoc (A B C : Arm) : (A.place B).place C=A.place (B.place C) := by
  simp only [place,add_assoc,union_assoc,image_union,image_image,Function.comp_def]
  simp [sub_sub,add_comm]

theorem Arm.flip_place (b : Bool) (A B : Arm) :
    (A.place B).flip b=(B.flip b).place (A.flip b) := by
  have f (x y : Pt) : spin b (x+y)=spin b x+spin b y := by
    cases b <;> ext <;> simp [spin] <;> omega
  have u : (fun p => turn b (spin b (A.step+B.step)) (p-A.step))=turn b (spin b B.step) := by
    funext p
    rw [show turn b (spin b (A.step+B.step)) (p-A.step)=spin b ((A.step+B.step)+(p-A.step))
      from (f _ _).symm]
    rw [show A.step+B.step+(p-A.step)=B.step+p by abel, f]
    rfl
  have v : (fun p => turn b (spin b A.step) p - -spin b B.step)=turn b (spin b (A.step+B.step)) := by
    funext p
    unfold turn
    rw [f,sub_neg_eq_add]
    abel
  simp only [place,flip,image_union,image_image,Function.comp_def,u,v]
  rw [union_comm, f,neg_add_rev]

def hub : Finset Pt :=
  {(1,0),(1,2),(2,-1),(2,0),(2,1),(2,2),(3,0),(4,-2),(4,-1),(4,0),(4,1),(5,-2),(5,0)}

def atom (b x : Bool) : Arm :=
  let T := basic.first.tile (bit x)
  ⟨(7,-T.d - (if b then 0 else 1)),T.body⟩

def bridgeArm (b : Bool) : Arm :=
  let t : Pt := (6,if b then 0 else -3)
  ⟨t,hub.image (· - t)⟩

def arm (b x : Bool) : Arm :=
  let T := basic.step.tile (port b x)
  ⟨T.exit,T.body⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 14000

theorem break_up : ∀ b x, arm b x=(atom b x).place (bridgeArm b) := by
  intro b x
  cases b <;> cases x <;> apply Arm.by_parts <;> decide +kernel

theorem flip_atom : ∀ b x, (atom b x).flip b=atom b (toggle b x) := by
  intro b x
  cases b <;> cases x <;> apply Arm.by_parts <;> decide +kernel

theorem flip_bridge : ∀ b, (bridgeArm b).flip b=bridgeArm b := by
  intro b
  cases b <;> apply Arm.by_parts <;> decide +kernel

end Hex.Honey.Charge
