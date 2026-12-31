import SummitWhole
import PathFacts

/-! Every tree omitted from the eight contributes at least one additional congruence class, certified by actual witnesses. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Grow.Saddle.Gauge
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt}
  {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {n d e l m : ℕ} {Z W : Stock}

open Books Census16 PointGroup Shores Books.Sections.Policy

def absentIndex (i : Fin 24) := if i.val<21 then i.val+6 else if i.val=21 then 28 else i.val+8

set_option maxRecDepth 14000 in
set_option maxHeartbeats 13000000 in
theorem absent_test :
    (∀ i, absentIndex i ∈ cases32 ∧ (sheet (absentIndex i+1)).1.length≠3 ∧
      sheet (absentIndex i+1)≠sheet 28 ∧ sheet (absentIndex i+1)≠sheet 30) ∧
    ∀ i j, sheet (absentIndex i+1)=sheet (absentIndex j+1) → i=j := by
  decide +kernel

theorem absent_witness (i : Fin 24) :
    ∃ A, OtherTrees A ∧ OfTree (absentIndex i+1) A := by
  obtain ⟨r,p,q,t⟩ := absent_test.1 i
  obtain ⟨A,_,a⟩ := realized r
  refine ⟨A,⟨a.1,?_⟩,a⟩
  rintro (x|x|x)
  · exact p ((minimal_length a).mp x)
  · exact disjoint_trees q a x
  exact disjoint_trees t a x

theorem room_lower (a : CountsClasses OtherTrees n) : 24≤n := by
  obtain ⟨f,_,v⟩ := a
  choose g b t using absent_witness
  choose x y using fun i => ((v _).mp (b i)).exists
  have m : Function.Injective x := by
    intro i j e
    have z := y i
    rw [e] at z
    exact absent_test.2 i j (unique_frame (t i) (t j) (z.symm.trans (y j)))
  simpa using Fintype.card_le_of_injective x m

theorem new_lower (a : CountsClasses EightTrees 252025) : 252049≤Grow.N 10 := by
  have h := room_lower (rest_counts a).2
  omega

end Grow.Saddle.Gauge

end Hex.Honey
