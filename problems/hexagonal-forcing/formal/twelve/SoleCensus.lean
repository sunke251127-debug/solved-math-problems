import SoleInverse

/-! Exact number of single trivalent groups in the two permitted congruence classes. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Single
open World Delta
variable {D : World} {k r h a b c u v w x y z n m : ℕ} {X : Multiset ℕ}

def firstList (n : ℕ) := ties (75+35*n) 35 (paired n)
def firstD (n : ℕ) := ties (84+35*n) 35 (paired n)
def firstE (n : ℕ) := table (84+35*n) 22 35 (simple n)
def firstB (n : ℕ) := table (84+35*n) 44 35 (simple n)
def firstC (n : ℕ) := ties (84+35*n) 22 (raised n)

def secondList (n : ℕ) := firstD n ∪ (firstE n ∪ (firstB n ∪ firstC n))

theorem first_mem : X ∈ firstList n ↔ Group (75+35*n) 2 X := by
  simp [Group]
  exact index_paired (h:=75+35*n) (x:=5) (y:=35) (n:=n) (by omega)

theorem memD : X ∈ firstD n ↔ From (84+35*n) 14 35 35 X :=
  index_paired (by omega)
theorem memE : X ∈ firstE n ↔ From (84+35*n) 27 22 35 X :=
  index_simple (by omega)
theorem memB : X ∈ firstB n ↔ From (84+35*n) 5 44 35 X :=
  index_simple (by omega)
theorem memC : X ∈ firstC n ↔ From (84+35*n) 5 22 57 X :=
  index_raised (h:=84+35*n) (x:=5) (y:=22) (n:=n) (by omega)

theorem second_mem : X ∈ secondList n ↔ Group (84+35*n) 3 X := by
  simp [secondList,Group,memD,memE,memB,memC]

theorem first_count (n : ℕ) : (firstList n).card=(n+2)^2/4 := by
  rw [firstList,ties_count _ _ n _ (fun i j g => (paired_mem n i j).mp g)
    (by omega) (by omega),paired_card]

theorem collapse (n : ℕ) :
    (secondList n).card=(firstD n).card+((firstE n).card+((firstB n).card+(firstC n).card)) := by
  have split : ∀ {U V : Finset (Multiset ℕ)} {x y z a b c : ℕ},
      (∀ X, X ∈ U → From (84+35*n) x y z X) →
      (∀ X, X ∈ V → From (84+35*n) a b c X) →
      ({x%35,y%35,z%35} : Multiset ℕ)≠{a%35,b%35,c%35} → Disjoint U V := by
    intro U V x y z a b c s t p
    exact disjoint_left.mpr fun {_} u v =>
      p ((stamps_from (s _ u)).symm.trans (stamps_from (t _ v)))
  have d := fun X => (memD (n:=n) (X:=X)).mp
  have e := fun X => (memE (n:=n) (X:=X)).mp
  have b := fun X => (memB (n:=n) (X:=X)).mp
  have c := fun X => (memC (n:=n) (X:=X)).mp
  have u : Disjoint (firstB n) (firstC n) := split b c (by decide)
  have v : Disjoint (firstE n) (firstB n ∪ firstC n) :=
    disjoint_union_right.mpr ⟨split e b (by decide),split e c (by decide)⟩
  have w : Disjoint (firstD n) (firstE n ∪ (firstB n ∪ firstC n)) :=
    disjoint_union_right.mpr ⟨split d e (by decide),disjoint_union_right.mpr
      ⟨split d b (by decide),split d c (by decide)⟩⟩
  rw [secondList,card_union_of_disjoint w,card_union_of_disjoint v,card_union_of_disjoint u]

theorem second_count (n : ℕ) : (secondList n).card=(n+1)*(3*n+8)/2 := by
  have a : (firstD n).card=(paired n).card := ties_count _ _ n _
    (fun i j g => (paired_mem n i j).mp g) (by omega) (by omega)
  have b : (firstE n).card=(simple n).card :=
    simple_count _ _ _ _ (by omega) (by omega) (by omega) (by decide)
  have c : (firstB n).card=(simple n).card :=
    simple_count _ _ _ _ (by omega) (by omega) (by omega) (by decide)
  have d : (firstC n).card=(raised n).card := ties_count _ _ (n+1) _
    (fun i j g => ((raised_mem n i j).mp g).2) (by omega) (by omega)
  rw [collapse,a,b,c,d]
  have t := combined n
  have s := simple_twice n
  have f : (n+1)*(3*n+8)=(n+1)*(n+4)+2*((n+1)*(n+2)) := by ring
  rw [f]
  omega

end Shores.Single
end Hex.Honey
