import LarkUnion
import WrenRead

/-! All order-ten trees with a side of each of the two given sizes. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Sections

def bothRows := insert (3 : Fin 24) (insert 12 moreRows)

def Crossed (A : Finset Pt) := Optimal A 10 ∧ 0<(read A 20).card ∧ 0<(read A 37).card

theorem cross_iff : Crossed A ↔ OfTree 10 A ∨ OfTree 19 A := by
  refine ⟨fun h => (Wren.paired h.1).2.2.2.mp h.2,fun h => ?_⟩
  have a : Optimal A 10 := h.elim (fun x => x.1) (fun x => x.1)
  exact ⟨a,(Wren.paired a).2.2.2.mpr h⟩

theorem cross_sizes (x : Frequencies 10 ⟨43512,0,0,0⟩)
    (y : Frequencies 19 ⟨107298,0,0,0⟩) : Sizes Crossed 150810 301620 :=
  ((sizes x).merge (sizes y) (fun _ => disjoint_trees (by decide +kernel))).copy fun _ => cross_iff

theorem union_eighteen : Combined bothRows A ↔ Combined moreRows A ∨ Crossed A := by
  rw [bothRows,Combined,Combined,insert_row,insert_row,cross_iff]
  change EightTrees A ∨ OfTree 10 A ∨ OfTree 19 A ∨ Part moreRows A ↔ _
  tauto

theorem eighteen_test (o : Optimal A 10) :
    Combined bothRows A ↔ entries A=22 ∨ 20<Shores.regular A ∨
      (read A 24).card+(read A 20).card=3 ∨
      (read A 33).card+(read A 37).card+(read A 46).card=2 ∨
      (read A 20).card+(read A 37).card=2 := by
  rw [union_eighteen,sixteen_test o,Crossed,and_iff_right o]
  have r : (read A 20).card ≤ 1 := by
    have t : ∀ u ∈ Books.Sections.album, u.2.2.count 20 ≤ 1 := by decide +kernel
    obtain ⟨M,b⟩ := o.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr o.1,b⟩
    obtain ⟨u,w,g⟩ := exhibit_entry (D:=D) o
    rw [exact_count (D:=D) (by decide : 3≤10) o 20,entry_tally w g 20]
    exact t _ w
  have s := bound o
  have z := (Wren.paired o).1
  omega

theorem add_last_two (a : CountsClasses (OfTree 10) 43512) (b : CountsClasses (OfTree 19) 107298)
    (c : CountsClasses (Part moreRows) 281188) : CountsClasses (Part bothRows) 431998 :=
  plus (i:=3) a (plus (i:=12) b c (by decide)) (by decide)

theorem eighteen_lower (a : CountsClasses EightTrees 252025) (x : CountsClasses (Part bothRows) 431998) :
    684037≤Grow.N 10 ∧ CountsClasses (Tail bothRows) (Grow.N 10-684023) := by
  obtain ⟨t,y⟩ := split a x
  rw [show bothRows.card=10 by decide] at t
  exact ⟨by omega,y⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
