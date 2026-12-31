import OrchardBounds
import OrchardLabel7
import OrchardHidden7
import OrchardHidden4
import OrchardHidden5

/-! Sharp cases: two orders if labelled, six if hidden. The maximum cost eight always has the same two-order obstruction. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

namespace Orchard
open Sections Estuary Estuary.Lagoon Canopy Skeleton
variable {S T : Set ℕ} {l w domain : List ℕ} {book : ℕ → List Capsule}
  {s : Finset ℕ} {b : Bool} {n m : ℕ} {X Y : Tests}

open Canopy.Recovery

theorem seven (a : Survey atlasAt Recovery.domain) (h : Admitted S) :
    Budget b S 7 ↔ ¬ (10 ∈ S ∧ 13 ∈ S) := by
  have q : Budget b S 7 ↔ Avoid S [[10,13]] := by
    cases b
    · exact Hidden7.solve a S h
    exact Label7.solve a S h
  rw [q]
  simp [Avoid,Includes]

theorem top (a : Survey atlasAt Recovery.domain) (h : Admitted S) :
    IsLeast {i | Budget b S i} 8 ↔ 10 ∈ S ∧ 13 ∈ S := by
  constructor
  · intro w
    by_contra y
    exact absurd (w.2 (show 7 ∈ {i | Budget b S i} from (seven a h).mpr y)) (by decide)
  exact fun w => barrier 7 (easy a h) (fun y => (seven a h).mp y w)

theorem pair (a : Survey atlasAt Recovery.domain) :
    Example true (Members [10,13]) 7 := by
  have h : Admitted (Members [10,13]) := allowed (by decide +kernel)
  refine ⟨(top a h).mpr ⟨by simp [Members],by simp [Members]⟩,?_⟩
  intro T g
  apply (seven a (fun {_} j => h (g.1 j))).mpr
  rintro ⟨v,u⟩
  apply g.2
  intro k j
  simp only [Members,Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl|rfl
  · exact v
  exact u

theorem six (a : Survey atlasAt Recovery.domain) :
    Example false (Members [3,7,8,12,15,20]) 4 := by
  have h : Admitted (Members [3,7,8,12,15,20]) := allowed (by decide +kernel)
  exact sharp h (by decide +kernel) (by decide +kernel)
    (Hidden4.solve a) (Hidden5.solve a _ h)

end Orchard

end Hex.Honey.Books
