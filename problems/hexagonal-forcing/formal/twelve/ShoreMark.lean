import ShoreLink
import SpotLaw

/-! Recognition uses one local pattern around the terminal, evaluated on the detached part with just its contact added back. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

def Flag (p : Pt) (U : Finset Pt) :=
  ∃ X ⊆ U, (∃ x ∈ X, Adj p x) ∧ ∃ u ∈ patterns, WindowAt (insert p U) X u

structure Side (A : Finset Pt) (p : Pt) (U : Finset Pt) : Prop where
  sub : U ⊆ A
  pin : p ∈ A
  away : p ∉ U
  link : Meets U
  edge : BoundaryAt A U p
  flag : Flag p U

theorem local_spots (s : U ⊆ A) (h : p ∈ A) (v : X ⊆ U) (b : BoundaryAt A U p) :
    spots A X=spots (insert p U) X := by
  refine Subset.antisymm ?_ (inter_subset_inter (insert_subset h s) (Subset.refl _))
  intro y q
  obtain ⟨u,w⟩ := mem_inter.mp q
  obtain ⟨⟨x,m,d⟩,_⟩ := in_halo.mp w
  refine mem_inter.mpr ⟨mem_insert.mpr ?_,w⟩
  exact or_iff_not_imp_right.mpr (b _ (v m) _ u d)

theorem side_spot (s : Side D.A p U) (hk : 3≤k) (a : Optimal D.A k) :
    ∃ t : D.Gate, D.room t.val ⊆ U ∧ ∃ x ∈ D.room t.val, Adj p x := by
  obtain ⟨X,v,d,u,g,_,b,G,f,h⟩ := s.flag
  obtain ⟨t,e⟩ := detect (D:=D) (by omega) a g
    (X:=X) ⟨v.trans s.sub,b,G,f,(local_spots s.sub s.pin v s.edge).trans h⟩
  exact ⟨t,by rwa [e],by rwa [e]⟩

theorem Side.component_eq (a : Side A p U) (i : x ∈ U) : component (A.erase p) x=U := by
  have s : U ⊆ A.erase p := by
    intro q v
    refine mem_erase.mpr ⟨?_,a.sub v⟩
    rintro rfl
    exact a.away v
  ext y
  rw [in_component]
  refine ⟨fun ⟨_,g⟩ => g (fun t => t ∈ U) ?_ i,?_⟩
  · intro u _ z j d r
    by_contra v
    exact (mem_erase.mp j).1 (a.edge _ r _ (mem_erase.mp j).2 d v)
  intro m
  exact ⟨s m,fun P step r => a.link P
    (fun _ l _ d e => step _ (s l) _ (s d) e) _ i r _ m⟩

theorem Side.pin_eq (a : Side A p U) (b : Side A q U) : p=q := by
  obtain ⟨_,s,⟨x,m,h⟩,_⟩ := a.flag
  exact b.edge _ (s m) _ a.pin h.symm a.away

theorem Side.equal (a : Side A p U) (b : Side A p V) (m : x ∈ U) (n : x ∈ V) : U=V :=
  (a.component_eq m).symm.trans (b.component_eq n)

end Shores

end Hex.Honey
