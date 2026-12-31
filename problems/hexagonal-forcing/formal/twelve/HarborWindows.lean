import HarborFlood

/-! Global windows in an optimal drawing. Counting disjoint nonempty rooms gives a short completeness check for an explicit list. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Harbors
open World Grow.Rooms Shores
variable {D E : World} {p q x y z r o : Pt}
  {U V X Y S T K R L : Finset Pt} {c : Bool} {F : Chart c}

def Good (A : Finset Pt) := ∃ k, 3≤k ∧ Optimal A k

theorem Good.world (a : Good A) : ∃ D : World, D.A=A ∧ Good D.A := by
  obtain ⟨k,hk,b⟩ := a
  obtain ⟨M,e⟩ := b.2.1
  exact ⟨⟨A,M,flat_iff_holeFree.mpr b.1,e⟩,rfl,k,hk,b⟩

noncomputable def windows (A : Finset Pt) :=
  A.powerset.filter fun X => ∃ u ∈ patterns, WindowAt A X u

theorem win : X ∈ windows A ↔ ∃ u ∈ patterns, WindowAt A X u := by
  rw [windows,mem_filter,mem_powerset]
  refine ⟨And.right,fun r => ⟨?_,r⟩⟩
  obtain ⟨u,_,m⟩ := r
  exact m.1

theorem inside (h : X ∈ windows A) : X ⊆ A := mem_powerset.mp (mem_filter.mp h).1

theorem Good.room (a : Good D.A) (h : X ∈ windows D.A) :
    ∃ t : D.Gate, D.room t.val=X := by
  obtain ⟨k,hk,b⟩ := a
  obtain ⟨u,g,w⟩ := win.mp h
  exact detect (D:=D) (by omega) b g w

theorem window_count (hk : 3≤k) (a : Optimal A k) : (windows A).card=2*k := by
  obtain ⟨D,rfl,j⟩ := Good.world ⟨k,hk,a⟩
  let g := fun t : D.Gate => D.room t.val
  have e : windows D.A=univ.image g := by
    ext X
    rw [mem_image]
    constructor
    · intro h
      obtain ⟨t,j⟩ := Good.room j h
      exact ⟨t,mem_univ _,j⟩
    rintro ⟨t,_,rfl⟩
    exact win.mpr (pattern_here (by omega) a t)
  have i : Function.Injective g := by
    intro t u m
    obtain ⟨x,h⟩ := D.terminals.non t
    exact D.terminals.unique_cell h (show x ∈ g u from m ▸ (show x ∈ g t from h))
  rw [e,card_image_of_injective _ i,card_univ]
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  exact (D.side_totals hk l (D.clean_min a.2.2.1 a.2.2.2).2.1).1

theorem Good.connected (a : Good A) (h : X ∈ windows A) : X.Nonempty ∧ Meets X := by
  obtain ⟨D,rfl,j⟩ := a.world
  obtain ⟨t,rfl⟩ := Good.room j h
  exact ⟨D.terminals.non t,D.terminals.link t⟩

theorem Good.unique (a : Good A) (h : X ∈ windows A) (g : Y ∈ windows A)
    (i : x ∈ X) (j : x ∈ Y) : X=Y := by
  obtain ⟨D,rfl,l⟩ := a.world
  obtain ⟨t,rfl⟩ := Good.room l h
  obtain ⟨u,rfl⟩ := Good.room l g
  have e : t=u := D.terminals.unique_cell i j
  rw [e]

theorem Good.basin (a : Good A) (h : X ∈ windows A) (i : p ∈ spots A X) (m : x ∈ X) :
    Shores.basin A X p=component (A.erase p) x := by
  obtain ⟨D,rfl,k,hk,b⟩ := a.world
  exact (Contact.component hk b ⟨win.mp h,i⟩ m).symm

end Harbors

end Hex.Honey
