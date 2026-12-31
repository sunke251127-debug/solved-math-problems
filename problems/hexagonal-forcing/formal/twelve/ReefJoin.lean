import CliffJoin
import ReefCode

/-! Two more rows distinguished by simultaneous 24- and 37-cell readings. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

def twiceRows := insert (5 : Fin 24) (insert 17 pairedRows)

def HasTwin (A : Finset Pt) := Optimal A 10 ∧ 0<(read A 37).card ∧ 2≤(read A 24).card ∧
  (17≤(read A 2).card ∨ 0<(read A 7).card)

theorem twin_iff : HasTwin A ↔ OfTree 12 A ∨ OfTree 24 A := by
  constructor
  · rintro ⟨a,p,q,r⟩
    have f := Reef.identify a
    rw [← f.2.2.1,← f.2.2.2]
    tauto
  intro h
  have a : Optimal A 10 := by rcases h with h|h <;> exact h.1
  have f := Reef.identify a
  rw [← f.2.2.1,← f.2.2.2] at h
  exact ⟨a,by tauto⟩

theorem twin_sizes (x : Frequencies 12 ⟨141698,0,0,0⟩) (y : Frequencies 24 ⟨55493,0,0,0⟩) :
    Sizes HasTwin 197191 394382 :=
  ((sizes x).merge (sizes y) (fun _ => disjoint_trees (by decide +kernel))).copy
    (fun _ => twin_iff)

theorem union_twenty_seven : Combined twiceRows A ↔ Combined pairedRows A ∨ HasTwin A := by
  rw [twiceRows,Combined,Combined,insert_row,insert_row,twin_iff]
  change EightTrees A ∨ OfTree 12 A ∨ OfTree 24 A ∨ Part pairedRows A ↔ _
  tauto

theorem add_twice (a : CountsClasses (OfTree 12) 141698) (b : CountsClasses (OfTree 24) 55493)
    (e : CountsClasses (Part pairedRows) 1604405) : CountsClasses (Part twiceRows) 1801596 :=
  plus (i:=5) a (plus (i:=17) b e (by decide)) (by decide)

theorem twenty_seven_lower (a : CountsClasses EightTrees 252025) (x : CountsClasses (Part twiceRows) 1801596) :
    2053626≤Grow.N 10 ∧ CountsClasses (Tail twiceRows) (Grow.N 10-2053621) := by
  obtain ⟨t,y⟩ := split a x
  rw [show twiceRows.card=19 by decide] at t
  exact ⟨by omega,y⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
