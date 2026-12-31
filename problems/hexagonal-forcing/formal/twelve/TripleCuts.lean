import RoomMark
import TrineCore
import NonaGate

/-! At order nine exactly one six-cell room can be present. Its second moment identifies the occupied shape of the ternary terminal. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Rooms
open World
variable {D E : World} {m w : ℤ}

def sixMarks : List ℤ := [168,94,136]

theorem triple_entry (h : m ∈ sixMarks) (a : Traced m D.A) :
    ∃ t ∈ D.forks 3, inertia (D.room t.val)=m := by
  obtain ⟨t,d⟩ := holds (D:=D) rfl a.2
  refine ⟨t,(D.at_fork 3).mpr ?_,d⟩
  have b := number (D:=D) (by decide : 3≤9) a.1 t
  rw [← d] at h
  simp only [sixMarks,List.mem_cons,List.not_mem_nil,or_false] at h b
  omega

theorem has_three (h : m ∈ sixMarks) (a : Traced m A) : HasTriple A := by
  obtain ⟨M,u⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,u⟩
  obtain ⟨t,c,_⟩ := triple_entry (D:=D) h a
  exact ⟨D,rfl,t,c⟩

theorem one_mark (h : m ∈ sixMarks) (p : w ∈ sixMarks) (a : Traced m A)
    (b : Traced w A) : m=w := by
  obtain ⟨M,u⟩ := a.1.2.1
  let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1.1,u⟩
  obtain ⟨t,c,e⟩ := triple_entry (D:=D) h a
  obtain ⟨x,y,z⟩ := triple_entry (D:=D) p b
  obtain ⟨_,g⟩ := D.nine_star trine_tables a.1 c
  rw [g.triple,mem_singleton] at y
  rw [← e,← z,y]

theorem traced_move (p : Congruent A B) (a : Traced m A) : Traced m B :=
  ⟨p.convey a.1,transport p a.1 a.2⟩

end Grow.Rooms

end Hex.Honey
