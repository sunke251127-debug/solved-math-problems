import CrestJoin
import CliffRead

/-! Merge the four rows with both side lengths, accounting for every remaining order-ten family. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

def pairedRows := insert (4 : Fin 24) (insert 18 (insert 19 (insert 22 fullRows)))

def HasPair (A : Finset Pt) := Optimal A 10 ∧ 0<(read A 29).card ∧ 0<(read A 37).card

theorem pair_iff : HasPair A ↔ OfTree 11 A ∨ OfTree 25 A ∨ OfTree 26 A ∨ OfTree 31 A := by
  refine ⟨fun h => (Cliff.paired h.1).2.2.2.2.2.mp h.2,fun h => ?_⟩
  have a : Optimal A 10 := by rcases h with h|h|h|h <;> exact h.1
  exact ⟨a,(Cliff.paired a).2.2.2.2.2.mpr h⟩

theorem paired_sizes (w : Frequencies 11 ⟨179939,0,0,0⟩) (x : Frequencies 25 ⟨240433,0,0,0⟩)
    (y : Frequencies 26 ⟨219936,0,0,0⟩) (z : Frequencies 31 ⟨218463,0,0,0⟩) :
    Sizes HasPair 858771 1717542 := by
  have u := (sizes y).merge (sizes z) (fun _ => disjoint_trees (by decide +kernel))
  have v := (sizes x).merge u (fun _ h t => t.elim
    (disjoint_trees (by decide +kernel) h) (disjoint_trees (by decide +kernel) h))
  have a := (sizes w).merge v (fun _ h t => t.elim
    (disjoint_trees (by decide +kernel) h) (fun g => g.elim
    (disjoint_trees (by decide +kernel) h) (disjoint_trees (by decide +kernel) h)))
  exact a.copy (fun _ => pair_iff)

theorem union_twenty_five : Combined pairedRows A ↔ Combined fullRows A ∨ HasPair A := by
  rw [pairedRows,Combined,Combined,insert_row,insert_row,insert_row,insert_row,pair_iff]
  change EightTrees A ∨ OfTree 11 A ∨ OfTree 25 A ∨ OfTree 26 A ∨ OfTree 31 A ∨ Part fullRows A ↔ _
  tauto

theorem add_paired (a : CountsClasses (OfTree 11) 179939) (b : CountsClasses (OfTree 25) 240433)
    (c : CountsClasses (OfTree 26) 219936) (d : CountsClasses (OfTree 31) 218463)
    (e : CountsClasses (Part fullRows) 745634) : CountsClasses (Part pairedRows) 1604405 :=
  plus (i:=4) a (plus (i:=18) b (plus (i:=19) c (plus (i:=22) d e (by decide))
    (by decide)) (by decide)) (by decide)

theorem twenty_five_lower (a : CountsClasses EightTrees 252025) (x : CountsClasses (Part pairedRows) 1604405) :
    1856437≤Grow.N 10 ∧ CountsClasses (Tail pairedRows) (Grow.N 10-1856430) := by
  obtain ⟨t,y⟩ := split a x
  rw [show pairedRows.card=17 by decide] at t
  exact ⟨by omega,y⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
