import RosetteTriangle

/-! The marked center determines an absolute coordinate system, including chirality. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Grow.Rosette
open Seat Outpost
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000

theorem aimed (g : Pose) : g=aiming (g.map pointA) g.turn g.mirror := by
  cases g
  simp [aiming,Pose.map]

theorem anchored {c : Bool} (F : Chart c)
    (h : kernelCells.image F.f ⊆ kernelCells) : ∀ p, F.f p=p := by
  obtain ⟨g,e⟩ := F.poses
  rw [e] at h ⊢
  have keep (q : Pt) (m : q ∈ kernelCells) : g.map q ∈ kernelCells :=
    h (mem_image_of_mem _ m)
  have w := aimed g
  have q := aim_test (g.map pointA) (keep _ triangle.1) g.turn g.mirror
  rw [← w] at q
  obtain ⟨a,i,b⟩ := q (keep _ triangle.2.2) (keep _ triangle.2.1)
  rw [a,i,b] at w
  intro p
  rw [w]
  simp [aiming,Pose.map,Chart.rot]

theorem fixed {c d : Bool} (F : Chart c) (G : Chart d)
    (e : (kernelCells.image F.f).image G.f ⊆ kernelCells.image F.f) :
    ∀ p, G.f p=p := by
  let U := F.inverse.comp (G.comp F)
  have m : kernelCells.image U.f ⊆ kernelCells := by
    intro y n
    obtain ⟨p,h,rfl⟩ := mem_image.mp n
    obtain ⟨q,r,s⟩ := mem_image.mp (e (mem_image_of_mem G.f (mem_image_of_mem F.f h)))
    change F.inverse.f (G.f (F.f p)) ∈ kernelCells
    rwa [← s,F.undo]
  intro p
  obtain ⟨q,rfl⟩ := F.onto p
  have y : F.inverse.f (G.f (F.f q))=q := anchored U m q
  exact (F.redo _).symm.trans (congrArg F.f y)

theorem unique_axes {c d : Bool} (F : Chart c) (G : Chart d)
    (e : kernelCells.image F.f=kernelCells.image G.f) :
    F.f=G.f := by
  have q := fixed G (F.comp G.inverse) (by
    rw [image_image]
    change kernelCells.image ((F.f ∘ G.inverse.f) ∘ G.f) ⊆ _
    simp only [Function.comp_def,G.undo]
    exact e.subset)
  funext p
  have v : F.f (G.inverse.f (G.f p))=G.f p := q _
  rwa [G.undo] at v

end Grow.Rosette
end Hex.Honey
