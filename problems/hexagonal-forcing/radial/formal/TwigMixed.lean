import TwigStep

/-! The new joint has two directed sizes. External charges pass through to the opposite sides of the cut. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {M N W : Loads}

theorem seam_panel (b : Dock A B o) (h : Harbors.Mouth A X o p)
    (a : Good (A ∪ B)) (w : Y ∈ windows (A ∪ B)) (t : o ∈ Y)
    (e : spots (A ∪ B) Y={p,q}) (r : q ∈ B) (ne : q≠o)
    (s : OnBoard A M) (l : OnBoard (A \ X) M)
    (hN : OnBoard (B \ component (B.erase q) o) N) :
    panel (A ∪ B) Y (M++N)={2+(B.card-1)+loadSize N,2+A.card+loadSize M} := by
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
  have inner : charge (basin (A ∪ B) Y p) N=loadSize N := by
    have f : p ∈ spots (A ∪ B) Y := e.symm ▸ mem_insert_self _ _
    have kN : OnBoard B N := fun r m => (mem_sdiff.mp (hN r m)).1
    rw [a.basin w f t,outside_charge kN (closure_members b i j m).2,
      if_pos (component_non (mem_erase.mpr ⟨j,b.left⟩))]
  have outer_zero : charge (basin (A ∪ B) Y q) N=0 := by
    have f : q ∈ spots (A ∪ B) Y := e.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have l := (closure_members b.swap b.right ne.symm r).1
    have v : ∀ u ∈ B \ component (B.erase q) o,
        u ∈ component ((B ∪ A).erase q) o ↔ o ∈ (∅ : Finset Pt) := by
      intro u m
      rw [l _ (mem_sdiff.mp m).1]
      exact iff_of_false (mem_sdiff.mp m).2 (notMem_empty _)
    rw [a.basin w f t,union_comm,outside_charge hN v,if_neg (notMem_empty _)]
  rw [panel_pair e d,eq,second,add_charge,add_charge,old,extra,inner,outer_zero,zero_add,add_zero]

theorem Step.two_sides (c : Step A g) (l : OnBoard (A \ (outlet g).area) M)
    (r : OnBoard (outer g 1 \ component ((outer g 1).erase (ahead g)) (tip g)) N)
    (t : Gauge) (linear : LinearPair t) :
    value (A ∪ ray g 1) (M++N) t =
      value A ((tip g,35+loadSize N)::M) t +
      bank (outer g 1) (tip g) ((tip g,A.card-1+loadSize M)::N) t +
      t {2+A.card+loadSize M} := by
  have s : OnBoard A M := fun b m => (mem_sdiff.mp (l b m)).1
  have v : OnBoard (outer g 1) N := fun b m => (mem_sdiff.mp (r b m)).1
  have h := c.mouth
  have h' : Good (A ∪ outer g 1) := by rw [c.union];exact c.live
  obtain ⟨w,e⟩ := c.joint_info
  obtain ⟨b,d⟩ := at_tip g 0
  have a : Disjoint (outlet g).area (A \ (outlet g).area) :=
      disjoint_left.mpr (fun _ q y => (mem_sdiff.mp y).2 q)
  have z := seam_panel c.dock h h' w (hinge_in g) e b d s l r
  have u := mouth_panel h a l (35+loadSize N)
  have x := banks c.dock h' s v t
  rw [show (outer g 1).card-1=35 by rw [outer_size]] at x z
  rw [← c.union,at_mouth h' w (hinge_in _),at_mouth c.good h.window h.start,z,u,linear]
  rw [add_assoc 2 35 (loadSize N)]
  unfold bank at *
  omega

end Radial
end Hex.Honey
