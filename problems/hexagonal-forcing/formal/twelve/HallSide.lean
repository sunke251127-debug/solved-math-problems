import SixCells

/-! A nonempty balanced set of vertices with no exits of one colour is a union of matching pairs, simultaneously for every perfect matching. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World)

variable {U W : Finset V} {e : Seg} {c : Bool} {v z : V}

def Shut (A : Finset Pt) (U : Finset V) (c : Bool) :=
  ∀ e ∈ edges A, endAt c e ∈ U → endAt (!c) e ∈ U

structure Tight (A : Finset Pt) (U : Finset V) (c : Bool) : Prop where
  sub : U ⊆ verts A
  present : U.Nonempty
  balance : (colour U true).card=(colour U false).card
  shut : Shut A U c

theorem matched_once (s : U ⊆ D.U) : ∀ v ∈ U, net.degree D.pairs v=1 := by
  intro x h
  obtain ⟨e,b,w⟩ := D.chosen (s h)
  refine card_eq_one.mpr ⟨e,?_⟩
  ext f
  rw [mem_filter,mem_singleton]
  exact ⟨fun m => D.chosen_unique (D.inPairs.mp m.1) b m.2 w,
    by rintro rfl;exact ⟨D.inPairs.mpr b,w⟩⟩

theorem shut_pairs (t : Tight D.A U c) : load D.pairs U c=load D.pairs U (!c) := by
  apply eq_of_subset_of_card_le
  · intro e m
    obtain ⟨b,h⟩ := in_load.mp m
    exact in_load.mpr ⟨b,t.shut _ (D.edge_sub (D.inPairs.mp b)) h⟩
  simp only [load_regular (D.matched_once t.sub),mul_one]
  cases c <;> simp [t.balance]

theorem through_pair (t : Tight D.A U c) (r : D.selectedEdge e) :
    net.left e ∈ U ↔ net.right e ∈ U := by
  have p : endAt c e ∈ U ↔ endAt (!c) e ∈ U := by
    have z := Finset.ext_iff.mp (D.shut_pairs t) e
    simpa only [in_load,D.inPairs,r,true_and] using z
  cases c
  · exact p.symm
  exact p

end Hex.Honey.World
