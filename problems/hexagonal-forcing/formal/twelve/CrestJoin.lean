import WrenJoin
import CrestCode

/-! The right branch of size 46 adds three new rows. Their labels are read from two smaller side counts. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

def fullRows := insert (7 : Fin 24) (insert 9 (insert 15 bothRows))

def Deep (A : Finset Pt) := Optimal A 10 ∧ 0<(read A 46).card ∧
  (read A 24).card+(read A 20).card=2

theorem deep_iff : Deep A ↔ OfTree 14 A ∨ OfTree 16 A ∨ OfTree 22 A := by
  refine ⟨fun h => (Swift.recognize h.1).2.1.mp h.2,fun h => ?_⟩
  have a : Optimal A 10 := h.elim (fun x => x.1)
    (fun t => t.elim (fun x => x.1) (fun x => x.1))
  exact ⟨a,(Swift.recognize a).2.1.mpr h⟩

theorem deep_index (h : Deep A) :
    OfTree (14+2*(read A 20).card+6*(read A 7).card) A := by
  obtain ⟨a,g,q⟩ := h
  obtain ⟨⟨_,b,w⟩,p,r,s,t⟩ := Swift.recognize a
  obtain ⟨d,e⟩ := (w g).2 q
  rcases p.mp ⟨g,q⟩ with h|h|h
  · have j := (r.mpr h).2
    rw [show 14+2*(read A 20).card+6*(read A 7).card=14 by omega]
    exact h
  · obtain ⟨_,_,j,k⟩ := s.mpr h
    rw [show 14+2*(read A 20).card+6*(read A 7).card=16 by omega]
    exact h
  obtain ⟨_,_,j,k⟩ := t.mpr h
  rw [show 14+2*(read A 20).card+6*(read A 7).card=22 by omega]
  exact h

theorem deep_sizes (x : Frequencies 14 ⟨58635,0,0,0⟩)
    (y : Frequencies 16 ⟨74285,0,0,0⟩) (z : Frequencies 22 ⟨180716,0,0,0⟩) :
    Sizes Deep 313636 627272 := by
  have sub := (sizes y).merge (sizes z) (fun _ => disjoint_trees (by decide +kernel))
  have all := (sizes x).merge sub (fun _ h t => t.elim
    (disjoint_trees (by decide +kernel) h) (disjoint_trees (by decide +kernel) h))
  exact all.copy (fun _ => deep_iff)

theorem union_twenty_one : Combined fullRows A ↔ Combined bothRows A ∨ Deep A := by
  rw [fullRows,Combined,Combined,insert_row,insert_row,insert_row,deep_iff]
  change EightTrees A ∨ OfTree 14 A ∨ OfTree 16 A ∨ OfTree 22 A ∨ Part bothRows A ↔ _
  tauto

theorem add_deep (a : CountsClasses (OfTree 14) 58635) (b : CountsClasses (OfTree 16) 74285)
    (c : CountsClasses (OfTree 22) 180716) (d : CountsClasses (Part bothRows) 431998) :
    CountsClasses (Part fullRows) 745634 :=
  plus (i:=7) a (plus (i:=9) b (plus (i:=15) c d (by decide)) (by decide)) (by decide)

theorem twenty_one_lower (a : CountsClasses EightTrees 252025) (x : CountsClasses (Part fullRows) 745634) :
    997670≤Grow.N 10 ∧ CountsClasses (Tail fullRows) (Grow.N 10-997659) := by
  obtain ⟨t,y⟩ := split a x
  rw [show fullRows.card=13 by decide] at t
  exact ⟨by omega,y⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
