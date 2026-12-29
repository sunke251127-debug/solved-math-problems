import HallRoom

/-! Locality is literal. Agreeing on a set of tested cells and its one-cell neighbourhood suffices for all subtests used in minimisation. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {b : D.Block} {t u : D.Gate} {k : ℕ}
variable {U : Finset V} {e : Seg} {c : Bool} {v z : V} {X Y A : Finset Pt}

def NearRoom (X : Finset Pt) (q : Pt) := ∃ p ∈ X, q=p ∨ Adj q p
def SameAround (X A B : Finset Pt) := ∀ q, NearRoom X q → (q ∈ A ↔ q ∈ B)

variable {B : Finset Pt}

theorem SameAround.flip (h : SameAround X A B) : SameAround X B A :=
  fun q m => (h q m).symm

theorem SameAround.shrink (h : SameAround X A B) (f : Y ⊆ X) : SameAround Y A B := by
  rintro q ⟨p,s,r⟩
  exact h q ⟨p,f s,r⟩

theorem neighbour_of_shared_vertex {p : Pt} (w : v ∈ corners p) (s : v ∈ verts X) : NearRoom X p := by
  obtain ⟨q,y,k⟩ := mem_verts.mp s
  exact ⟨q,y,share_corner w k⟩

theorem reach_shared {p : Pt} (m : e ∈ sides p) (r : endAt c e ∈ verts X) :
    NearRoom X p := by
  apply neighbour_of_shared_vertex _ r
  cases c
  · exact (sides_ends m).2
  exact (sides_ends m).1

theorem TrialRoom.transport (r : TrialRoom A X) (h : SameAround X A B) : TrialRoom B X := by
  have s : X ⊆ B := fun x t => (h _ ⟨_,t,Or.inl rfl⟩).mp (r.sub t)
  refine ⟨s,r.linked,r.sizes,?_,?_⟩
  · intro p m q
    have z := neighbour_of_shared_vertex (has_corner p 0) (q (has_corner p 0))
    exact r.full p ((h p z).mpr m) q
  obtain ⟨c,w⟩ := r.test
  refine ⟨c,verts_mono s,w.present,w.balance,?_⟩
  intro e m j
  obtain ⟨q,b,u⟩ := mem_edges.mp m
  exact w.shut e (mem_edges.mpr ⟨q,(h q (reach_shared u j)).mpr b,u⟩) j

theorem LocalEnd.transport (r : LocalEnd A X) (h : SameAround X A B) : LocalEnd B X :=
  ⟨r.1.transport h,fun _ m v => r.2 _ m (v.transport (h.flip.shrink m))⟩

theorem end_by_neighbours (h : SameAround X A B) : LocalEnd A X ↔ LocalEnd B X :=
  ⟨fun r => r.transport h,fun r => r.transport h.flip⟩

end Hex.Honey.World
