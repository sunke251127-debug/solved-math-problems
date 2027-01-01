import GroveFacts
import PortDegrees
import RosettePatch

/-! Every isometry of the whole board carries the intrinsic central patch into the corresponding patch, even with independently chosen matchings. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
open Grow.Rosette

theorem Core.six_iff (p : Core D r k) (i : D.Area) : i.val.card=6 ↔ i=r := by
  have c := p.data.2.2.1
  have b := p.four.size
  unfold massAt at c
  refine ⟨?_,fun h => by subst i;omega⟩
  intro h
  by_contra a
  rcases p.kind a with ⟨_,m,e,_⟩|⟨_,m,e⟩
  · change (D.figures i).q=4 at m
    unfold massAt at e
    omega
  change (D.figures i).q=6 at m
  unfold massAt at e
  omega

theorem Core.patch_map {r' : E.Area} {c : Bool} {F : Chart c}
    (p : Core D r k) (q : Core E r' k) (e : E.A=D.A.image F.f) :
    (D.centerPatch r).image F.f ⊆ E.centerPatch r' := by
  obtain ⟨j,a⟩ := place_area (D:=D) (E:=E) e r
  have w := (q.six_iff j).mp (by
    rw [a,card_image_of_injective _ F.inj]
    exact (p.six_iff r).mpr rfl)
  subst j
  rw [centerPatch,centerPatch,image_union,← place_clip_eq e a]
  refine union_subset_union (Subset.refl _) ?_
  intro y m
  obtain ⟨x,u,rfl⟩ := mem_image.mp m
  obtain ⟨t,b,h⟩ := mem_biUnion.mp u
  refine mem_biUnion.mpr ⟨_,place_joint e a b,?_⟩
  change F.f x ∈ E.room (placement e t.val)
  rw [place_room e]
  exact mem_image_of_mem _ h

theorem Core.patch_eq {r' : E.Area} {c : Bool} {F : Chart c}
    (p : Core D r k) (q : Core E r' k) (e : E.A=D.A.image F.f) :
    E.centerPatch r'=(D.centerPatch r).image F.f := by
  refine Subset.antisymm ?_ (p.patch_map q e)
  intro y m
  exact mem_image.mpr ⟨_,q.patch_map p (place_inverse e) (mem_image_of_mem _ m),F.redo y⟩

end Forests
end Hex.Honey
