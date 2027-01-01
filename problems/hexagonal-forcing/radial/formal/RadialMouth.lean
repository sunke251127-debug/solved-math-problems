import RadialRead
import RadialLoads

/-! A two-cell terminal acquires a second side. Its old side already includes the reserved cells of the branch. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M : Loads}

theorem panel_pair (e : spots A X={p,q}) (ne : p≠q) (L : Loads) :
    panel A X L={(basin A X p).card+charge (basin A X p) L,
      (basin A X q).card+charge (basin A X q) L} := by
  rw [panel,e,insert_val_of_notMem (show p ∉ ({q} : Finset Pt) by simp [ne]),
    singleton_val,Multiset.map_cons,Multiset.map_singleton]
  rfl

theorem two_total (h : Good A) (w : X ∈ windows A) (e : spots A X={p,q}) (ne : p≠q) :
    ((basin A X p).card-2)+((basin A X q).card-2)=A.card := by
  obtain ⟨D,rfl,j⟩ := h.world
  obtain ⟨t,rfl⟩ := Good.room j w
  obtain ⟨k,d,a⟩ := j
  have two := spots_size (by omega) a t
  rw [e,card_pair ne] at two
  have s := D.widths_sum d a t
  rw [← real_widths d a,panel_pair e ne [],← two] at s
  simp [center,charge] at s
  omega

theorem mouth_panel (h : Harbors.Mouth A X o p) (d : Disjoint X K) (l : OnBoard K M) (n : ℕ) :
    panel A X ((o,n)::M)={2+n} := by
  have z := outside_charge (X:=∅) (o:=o) (U:=X) l
    (fun _ t => iff_of_false (fun w => disjoint_left.mp d w t) (notMem_empty _))
  simp only [notMem_empty,if_false] at z
  have i : p ∈ spots A X := by rw [h.halo];simp
  rw [panel,h.halo,singleton_val,Multiset.map_singleton,
    h.good.basin h.window i h.start,h.fibre,h.two,charge,if_pos h.start,z,add_zero]

theorem joint_panel (b : Dock A B o) (h : Harbors.Mouth A X o p)
    (a : Good (A ∪ B)) (w : Y ∈ windows (A ∪ B)) (t : o ∈ Y)
    (e : spots (A ∪ B) Y={p,q}) (r : q ∈ B) (ne : q≠o)
    (s : OnBoard A M) (l : OnBoard (A \ X) M) :
    panel (A ∪ B) Y M={2+(B.card-1),2+A.card+loadSize M} := by
  obtain ⟨m,j,i⟩ := h.step
  have d : p≠q := fun z => j (b.overlap p m (z.symm ▸ r)).symm
  have eq : (basin (A ∪ B) Y p).card=2+(B.card-1) := by
    have f : p ∈ spots (A ∪ B) Y := e.symm ▸ mem_insert_self _ _
    rw [a.basin w f t,b.left_size i j m,h.fibre,h.two,if_pos h.start]
  have sum := two_total a w e d
  rw [eq,b.number (U:=A) (Subset.refl _) b.left] at sum
  have ca := card_pos.mpr (show A.Nonempty from ⟨_,b.left⟩)
  have second : (basin (A ∪ B) Y q).card=2+A.card := by omega
  have old : charge (basin (A ∪ B) Y p) M = 0 := by
    have f : p ∈ spots (A ∪ B) Y := e.symm ▸ mem_insert_self _ _
    rw [a.basin w f t]
    have z := (closure_members b i j m).1
    have v : ∀ u ∈ A \ X, u ∈ component ((A ∪ B).erase p) o ↔ o ∈ (∅ : Finset Pt) := by
      intro u m
      rw [z _ (mem_sdiff.mp m).1,h.fibre]
      exact iff_of_false (mem_sdiff.mp m).2 (notMem_empty _)
    rw [outside_charge l v,if_neg (notMem_empty _)]
  have extra : charge (basin (A ∪ B) Y q) M=loadSize M := by
    have f : q ∈ spots (A ∪ B) Y := e.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [a.basin w f t,union_comm]
    rw [outside_charge s (closure_members b.swap b.right ne.symm r).2,
      if_pos (component_non (mem_erase.mpr ⟨ne.symm,b.right⟩))]
  rw [panel_pair e d,eq,second,old,extra,add_zero]

end Radial
end Hex.Honey
