import OutpostFour
import RosetteMasks
import Grid4

/-! The finite test uses only the small hints. The invariant records the entire occupied arms and terminal whenever the tested badge has a nonempty payload. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

abbrev Print := Seat × Badge

def pencil (x : Print) := strokes x.1 x.2.hint

def gate (x : Print) :=
  lo x.1 :: hi x.1 :: x.2.room.map x.1.pose.map
def wings (x : Print) := x.2.arms.map x.1.pose.map

def placings (B : List Pt) (K : List Badge) : List Print :=
  B.flatMap fun p => (List.finRange 6).flatMap fun j =>
    let s : Seat := (p,j)
    if ear3 B s=true then
      (K.filter fun b => past3 B s b.hint).map (Prod.mk s)
    else []

def left : Print := (((3,4),2),t0)
def right : Print := (((5,3),5),t1)
def top : Print := (((3,6),1),d1)
def bottom : Print := (((5,5),0),d0)

abbrev Aligned (B : List Pt) (x y z : Print) :=
  B=cells4x1 ∧ ((x=left ∧ y=right) ∨ (x=right ∧ y=left)) ∧ (z=top ∨ z=bottom)

def tight (B : List Pt) :=
  (placings B long).all fun x => (placings B long).all fun y =>
    if apart (pencil x) (pencil y)=true then
      (placings B short).all fun z =>
        if (apart (pencil x) (pencil z) && apart (pencil y) (pencil z))=true then
          decide (Aligned B x y z)
        else true
    else true

variable {s : Seat} {B : List Pt} {K : List Badge} {v : Badge} {x y z : Print}

theorem placing (d : s.1 ∈ B) (h : ear3 B s=true) (m : v ∈ K)
    (n : past3 B s v.hint=true) : (s,v) ∈ placings B K := by
  refine List.mem_flatMap.mpr ⟨_,d,List.mem_flatMap.mpr ⟨s.2,List.mem_finRange _,?_⟩⟩
  change (s,v) ∈ if ear3 B s=true then
      (K.filter fun b => past3 B s b.hint).map (Prod.mk s) else []
  rw [if_pos h]
  exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨m,n⟩,rfl⟩

theorem forced (b : tight B=true) (l : x ∈ placings B long) (r : y ∈ placings B long)
    (m : z ∈ placings B short) (a : apart (pencil x) (pencil y)=true)
    (d : apart (pencil x) (pencil z)=true) (e : apart (pencil y) (pencil z)=true) :
    Aligned B x y z := by
  have s := List.all_eq_true.mp (List.all_eq_true.mp b x l) y r
  simp only [a,ite_true] at s
  have t := List.all_eq_true.mp s z m
  simp only [d,e,Bool.and_self,ite_true] at t
  exact of_decide_eq_true t

end Grow.Rosette
end Hex.Honey
