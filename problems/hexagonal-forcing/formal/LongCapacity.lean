import ArmCapacity
import TurnCredit
import PayBranch

namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
variable {A D S T X Y : Finset Pt} {P Q R : Patch} {f g : State} {v : V}
variable {k l m : ℕ} {b c : Bool} {U Z : Finset V} {F G : State → Prop}

structure LongCap (S X : Finset Pt) (b : Bool) (k : ℕ) : Prop where
  quiet : Ceiling (S ∪ X) (CapValue S b) (29*2^k)
  loud : Ceiling (S ∪ X) (CapValue S (!b)) (7*2^k)

structure BaseCap (A S T : Finset Pt) (b c : Bool) (k : ℕ) : Prop where
  qq : Ceiling A (fun f => CapValue S b f ∧ CapValue T c f) (6*2^k)
  ql : Ceiling A (fun f => CapValue S b f ∧ CapValue T (!c) f) (2^k)
  lq : Ceiling A (fun f => CapValue S (!b) f ∧ CapValue T c f) (2^k)
  ll : Ceiling A (fun f => CapValue S (!b) f ∧ CapValue T (!c) f) 0

theorem LongCap.move (a : LongCap S X b k) (E : Chart c) :
    LongCap (S.image E.f) (X.image E.f) (recolour c b) k := by
  constructor <;> rw [← image_union]
  · exact a.quiet.transport E
  rw [show (!recolour c b)=recolour c (!b) by cases b <;> cases c <;> rfl]
  exact a.loud.transport E

open Grow
theorem LongCap.turn {L : List Pt} (s : Seat) (h : LongCap basePair.toFinset L.toFinset true k) :
    LongCap (Seat.cap s).toFinset (turned s L).toFinset (tint s.2) k := by
  have u := h.move s.pose.chart
  rw [funext s.pose.action,← map_list,← map_list] at u
  have e : basePair.map s.pose.map=Seat.cap s := by
    simp [basePair,Seat.cap,Seat.first_ray,Seat.second_ray]
  rw [e] at u
  have g : recolour (!tint s.pose.turn) true=tint s.2 := by
    simp [recolour,Seat.pose]
  rw [g] at u
  exact u

end Hex.Honey
