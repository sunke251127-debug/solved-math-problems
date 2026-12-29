import HubShapes

/-! An anchored hub has no residual symmetry. There are only
twelve linear parts. The fixed contact determines the translation. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2500000

def retain (p : Pt) (i : I) (b : Bool) : Pose :=
  ⟨p-Chart.rot i (if b then (p.2,p.1) else p),i,b⟩

theorem retaining (g : Pose) {p : Pt} (v : g.map p=p) :
    g=retain p g.turn g.mirror := by
  have e := eq_sub_of_add_eq v
  cases g
  simp [retain]
  exact e

theorem fixed_hub_test :
    ∀ (i : I) (b : Bool), aligned hubCells hubCells (retain postA.1 i b)=true →
      i=0 ∧ b=false := by decide +kernel

theorem anchor_unique {c : Bool} (F : Chart c)
    (e : hubCells.toFinset=hubCells.toFinset.image F.f)
    (v : F.f postA.1=postA.1) : ∀ p, F.f p=p := by
  obtain ⟨g,w⟩ := F.poses
  rw [w] at e v ⊢
  have f : aligned hubCells hubCells g=true := by
    apply same_iff.mpr
    rwa [map_list,eq_comm]
  rw [retaining g v] at f
  obtain ⟨i,b⟩ := fixed_hub_test _ _ f
  intro p
  rw [retaining g v,i,b]
  simp [retain,Pose.map,Chart.rot]

theorem marked_hub_unique {c d : Bool} (F : Chart c) (G : Chart d)
    (e : hubCells.toFinset.image F.f=(hubCells.toFinset.image F.f).image G.f)
    (v : G.f (F.f postA.1)=F.f postA.1) : ∀ p, G.f p=p := by
  let U := F.inverse.comp (G.comp F)
  have m : hubCells.toFinset=hubCells.toFinset.image U.f := by
    change _=hubCells.toFinset.image (F.inverse.f ∘ (G.f ∘ F.f))
    rw [← image_image,← image_image,← e,image_image]
    simp [Function.comp_def,F.undo]
  have x : U.f postA.1=postA.1 := by
    change F.inverse.f (G.f (F.f postA.1))=_
    rw [v,F.undo]
  intro p
  obtain ⟨q,rfl⟩ := F.onto p
  have y : F.inverse.f (G.f (F.f q))=q := anchor_unique U m x q
  exact (F.redo _).symm.trans (congrArg F.f y)

end Hex.Honey.Grow
