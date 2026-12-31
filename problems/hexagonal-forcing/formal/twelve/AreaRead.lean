import AreaScale
import SidePair12

/-! Two different labels on one face certify a cell outside every terminal room. One repeated label certifies a common gate for two distinct areas. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {α β : Type} {u v : V} {p : Pt} {m : ℕ}

variable {f : α → α → Prop} {g : β → β → Prop}

theorem Coding.relabel (C : Coding A α f) (E : Coding A β g)
    (a : u ∈ verts A) (b : v ∈ verts A) :
    C.label u= C.label v → E.label u=E.label v := by
  intro d
  refine state_separates E.law fun t h => ?_
  obtain ⟨s,_,e⟩ := C.decode (E.max_of h)
  rw [← E.truth_send t a,← E.truth_send t b,← e,C.truth_send s a,C.truth_send s b,d]

namespace World
variable {D : World} {i j : D.Area}

theorem bare_cell (C : Coding D.A α f) (w : p ∈ D.A)
    (a : u ∈ corners p) (b : v ∈ corners p) (d : C.label u≠C.label v) :
    p ∈ D.rest := by
  refine mem_sdiff.mpr ⟨w,fun m => ?_⟩
  obtain ⟨t,z⟩ := D.terminals.at_all.mp m
  have e : D.lab u=D.lab v :=
    (D.room_label (t:=t) z a).trans (D.room_label (t:=t) z b).symm
  exact d (D.coding.relabel C (mem_verts.mpr ⟨_,w,a⟩) (mem_verts.mpr ⟨_,w,b⟩) e)

theorem detected_gate (C : Coding D.A α f) (n : j≠i)
    (a : u ∈ verts i.val) (b : v ∈ verts j.val) (e : C.label u=C.label v) :
    D.AdjArea i j := by
  have k : D.lab u=D.lab v :=
    C.relabel D.coding (D.site_sub i a) (D.site_sub j b) e
  obtain ⟨t,l,h,_⟩ := D.shared_label (D.atVertex a)
    (show D.lab u ∈ D.sites j by rw [k];exact D.atVertex b) n
  exact ⟨n,t,l,h⟩

end World

end Hex.Honey
