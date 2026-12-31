import LarkSum
import TrioFacts

/-! An intrinsic test for the union of sixteen complete shape classes at order ten. Only five individual lengths and two gross counts are needed. -/
namespace Hex.Honey.Grow.Saddle.Gauge
open Finset Books Census16 PointGroup Shores Books.Sections.Policy
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Completion

variable {A B : Finset Pt} {i j : Fin 24} {S T : Finset (Fin 24)} {m n p q : ℕ}

open Books.Trio

def fiveRows := insert (0 : Fin 24) threeRows
def moreRows := insert (1 : Fin 24) (insert 2 (insert 11 fiveRows))

theorem insert_row : Part (insert i S) A ↔ row i A ∨ Part S A := by
  simp [Part]

theorem short_add (a : CountsClasses (OfTree 7) 36187) (c : CountsClasses (Part threeRows) 32327) :
    CountsClasses (Part fiveRows) 68514 :=
  plus (i:=0) a c (by decide)

theorem long_add (a : CountsClasses (OfTree 8) 37115) (b : CountsClasses (OfTree 9) 51199)
    (c : CountsClasses (OfTree 18) 124360) (d : CountsClasses (Part fiveRows) 68514) :
    CountsClasses (Part moreRows) 281188 := by
  have y := plus (i:=11) c d (by decide)
  have z := plus (i:=2) b y (by decide)
  exact plus (i:=1) a z (by decide)

theorem group_more : Part moreRows A ↔
    OfTree 8 A ∨ OfTree 9 A ∨ OfTree 18 A ∨ OfTree 7 A ∨ Many A := by
  rw [moreRows,insert_row,insert_row,insert_row,fiveRows,insert_row,← many_iff]
  rfl

theorem sixteen_iff : Combined moreRows A ↔ EightTrees A ∨ Many A ∨ Longest A := by
  rw [Combined,group_more,long_iff,double_iff,nested_iff]
  have small (n : ℕ) (v : n=2 ∨ n=6) (h : OfTree n A) : EightTrees A := by
    left
    exact (minimal_length h).mpr (by rcases v with rfl|rfl <;> decide +kernel)
  have old : OfTree 30 A → EightTrees A := fun h => .inr (.inr h)
  have s := small 2 (.inl rfl)
  have t := small 6 (.inr rfl)
  tauto

theorem sixteen_test (o : Optimal A 10) :
    Combined moreRows A ↔ entries A=22 ∨ 20<Shores.regular A ∨
      (read A 24).card+(read A 20).card=3 ∨
      (read A 33).card+(read A 37).card+(read A 46).card=2 := by
  rw [sixteen_iff,eight_test o,Many,Longest]
  simp only [o,true_and]
  have b := bound o
  have h : 2≤(read A 37).card →
      (read A 33).card+(read A 37).card+(read A 46).card=2 := by omega
  tauto

theorem thirteen_lower (a : CountsClasses EightTrees 252025) (x : CountsClasses (Part fiveRows) 68514) :
    320558≤Grow.N 10 ∧ CountsClasses (Tail fiveRows) (Grow.N 10-320539) := by
  obtain ⟨t,y⟩ := split a x
  rw [show fiveRows.card=5 by decide] at t
  exact ⟨by omega,y⟩

theorem sixteen_lower (a : CountsClasses EightTrees 252025) (x : CountsClasses (Part moreRows) 281188) :
    533229≤Grow.N 10 ∧ CountsClasses (Tail moreRows) (Grow.N 10-533213) := by
  obtain ⟨t,y⟩ := split a x
  rw [show moreRows.card=8 by decide] at t
  exact ⟨by omega,y⟩

end Completion

end Hex.Honey.Grow.Saddle.Gauge
