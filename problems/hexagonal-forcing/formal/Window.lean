import ZeroArea
import Fins

/-! Geometric constraints on one side of a zero-defect contact.  The
visible cells here are a subset of the original terminals. -/
namespace Hex.Honey
open Finset
variable {c : Bool} {F : Chart c} {B Vv : Finset Pt}
structure Window (B Vv : Finset Pt) (F : Chart c) : Prop where
  hollow : (buried (halo B)).card=0
  whole : Flat (swell B ∪ Vv)
  dis : Disjoint (swell B) Vv
  bright : apex (swell B) ⊆ verts Vv
  point : F.f (0,0) ∈ halo B
  back : F.f (-1,0) ∈ B ∨ F.f (0,-1) ∈ B
  first : F.f (1,0) ∈ Vv
  free : ∀ p, Adj p (1,0) → p ≠ (0,1) → F.f p ∉ B ∪ Vv

namespace Window
variable (W : Window B Vv F)
include W
theorem step {i j k : Pt}
    (a : Adj i j) (b : Adj i k) (t : Adj j k)
    (m : F.f i ∈ swell B) (g : F.f j ∉ swell B ∪ Vv)
    (y : F.f k ∉ Vv) : F.f k ∈ swell B := by
  by_contra n
  exact bright_corner W.dis W.bright m g (fun u => (mem_union.mp u).elim n y)
    (F.adj a) (F.adj b) (F.adj t)

theorem at_gap : F.f (1,-1) ∉ B ∧ F.f (1,-1) ∉ Vv := by
  simpa only [mem_union,not_or] using W.free (1,-1) (by decide +kernel) (by decide +kernel)
theorem at_bend : F.f (2,-1) ∉ B ∧ F.f (2,-1) ∉ Vv := by
  simpa only [mem_union,not_or] using W.free (2,-1) (by decide +kernel) (by decide +kernel)
theorem at_top : F.f (2,0) ∉ B ∧ F.f (2,0) ∉ Vv := by
  simpa only [mem_union,not_or] using W.free (2,0) (by decide +kernel) (by decide +kernel)

theorem open_gap (x : F.f (1,-2) ∉ Vv) (y : F.f (2,-2) ∉ Vv) :
    F.f (0,-1) ∈ B := by
  have s : F.f (0,-1) ∈ swell B := W.back.elim
    (fun u => neighbour_swell u (F.adj (by decide +kernel))) (mem_union_left _)
  have r : F.f (1,-1) ∈ swell B := by
    by_contra a
    have g : F.f (1,-1) ∉ swell B ∪ Vv := fun w => (mem_union.mp w).elim a W.at_gap.2
    have t := W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) s g x
    have b := W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) t g y
    have v := W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) b g W.at_bend.2
    apply g
    apply W.whole.surround
    intro q h
    obtain ⟨i,rfl⟩ := F.back h
    rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem_union_left _ v
    · exact mem_union_right _ W.first
    · exact mem_union_left _ (mem_union_right _ W.point)
    · exact mem_union_left _ s
    · exact mem_union_left _ t
    · exact mem_union_left _ b
  by_contra n
  exact clear_triangle W.hollow W.point ((mem_union.mp s).resolve_left n)
    ((mem_union.mp r).resolve_left W.at_gap.1) (F.adj (by decide +kernel))
    (F.adj (by decide +kernel)) (F.adj (by decide +kernel))

theorem empty_bend (y : F.f (2,-2) ∉ B) (z : F.f (3,-2) ∉ B)
    (e : F.f (3,-1) ∉ B) : F.f (2,-1) ∉ swell B ∪ Vv := by
  intro m
  obtain ⟨u,t,a⟩ := (in_swell.mp ((mem_union.mp m).resolve_right W.at_bend.2)).resolve_left
    W.at_bend.1
  obtain ⟨i,rfl⟩ := F.back a.symm
  rcases (show ∀ i : I, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by decide +kernel) i with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact e t
  · exact W.at_top.1 t
  · exact disjoint_right.mp W.dis W.first (mem_union_left _ t)
  · exact W.at_gap.1 t
  · exact y t
  · exact z t

theorem forced (e : F.f (3,-1) ∉ B) :
    F.f (1,-2) ∈ B ∪ Vv ∨ F.f (2,-2) ∈ B ∪ Vv := by
  by_contra! m
  simp only [mem_union,not_or] at m
  have s := W.open_gap m.1.2 m.2.2
  have g : F.f (1,-1) ∈ halo B := in_halo.mpr
    ⟨⟨_,s,F.adj (by decide +kernel)⟩,W.at_gap.1⟩
  have x : F.f (1,-2) ∈ halo B := in_halo.mpr
    ⟨⟨_,s,F.adj (by decide +kernel)⟩,m.1.1⟩
  have n : F.f (2,-2) ∉ swell B := by
    intro u
    exact clear_triangle W.hollow g x ((mem_union.mp u).resolve_left m.2.1)
      (F.adj (by decide +kernel)) (F.adj (by decide +kernel)) (F.adj (by decide +kernel))
  have z : F.f (3,-2) ∉ B := fun u => n (neighbour_swell u (F.adj (by decide +kernel)))
  have u : F.f (1,-1) ∈ swell B := mem_union_right _ g
  exact n (W.step (by decide +kernel) (by decide +kernel) (by decide +kernel)
    u (W.empty_bend m.2.1 z e) m.2.2)

theorem side_clear (p : F.f (2,0) ∉ swell B)
    (y : F.f (2,-2) ∉ B ∪ Vv) (z : F.f (3,-2) ∉ B ∪ Vv)
    (e : F.f (3,-1) ∉ B ∪ Vv) : F.f (0,-1) ∉ B := by
  simp only [mem_union,not_or] at y z e
  have t := W.empty_bend y.1 z.1 e.1
  intro s
  have g : F.f (1,-1) ∈ swell B := neighbour_swell s (F.adj (by decide +kernel))
  have u := W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) g t y.2
  have v := W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) u t z.2
  have w := W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) v t e.2
  exact p (W.step (by decide +kernel) (by decide +kernel) (by decide +kernel) w t W.at_top.2)

end Window
end Hex.Honey
