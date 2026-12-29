import DuoGeo

/-! An isometry transports the whole region, including the exact
set of terminal cells retained in its two-cell truncations. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {D E : World} {i : D.Area} {j : E.Area} {t : D.Gate} {c : Bool} {F : Chart c}
variable (e : E.A=D.A.image F.f)
include e

theorem place_area (i : D.Area) : ∃ j : E.Area, j.val=i.val.image F.f := by
  obtain ⟨j,x⟩ := place_zone e i
  obtain ⟨l,y⟩ := place_zone (place_inverse e) j
  obtain ⟨p,m⟩ := (regions D.rest).non i
  have u : p ∈ l.val := by
    have w := y _ (x _ m)
    rwa [F.undo] at w
  have w : i=l := (regions D.rest).unique_cell m u
  subst l
  refine ⟨j,Subset.antisymm ?_ (image_subset_iff.mpr x)⟩
  exact fun p z => mem_image.mpr ⟨_,y p z,F.redo _⟩

theorem place_port (b : j.val=i.val.image F.f) (x : t ∈ D.split.neighbors i) :
    placedGate e t ∈ E.split.neighbors j := by
  obtain ⟨p,m,q,n,y⟩ := (D.split.adj _ _).mp ((D.split.at_i _ _).mp x)
  apply (E.split.at_i _ _).mpr
  apply (E.split.adj _ _).mpr
  refine ⟨F.f p,show F.f p ∈ j.val by rw [b];exact mem_image_of_mem _ m,F.f q,?_,F.adj y⟩
  change F.f q ∈ E.room (placement e t.val)
  rw [place_room e]
  exact mem_image_of_mem _ n

theorem place_clip_sub (b : j.val=i.val.image F.f) :
    (D.clip i).image F.f ⊆ E.clip j := by
  intro p m
  obtain ⟨p,v,rfl⟩ := mem_image.mp m
  rcases mem_union.mp v with q|q
  · exact mem_union_left _ (b.symm ▸ mem_image_of_mem _ q)
  obtain ⟨t,g,w⟩ := (D.sector i).in_visible.mp q
  obtain ⟨a,y,z,x⟩ := in_contact.mp w
  refine mem_union_right _ ((E.sector j).in_visible.mpr
    ⟨placedGate e t,place_port e b g,in_contact.mpr ⟨?_,F.f y,?_,F.adj x⟩⟩)
  · change F.f p ∈ E.room (placement e t.val)
    rw [place_room e]
    exact mem_image_of_mem _ a
  change F.f y ∈ j.val
  rw [b]
  exact mem_image_of_mem _ z

theorem place_clip_eq (b : j.val=i.val.image F.f) :
    E.clip j=(D.clip i).image F.f := by
  have a : i.val=j.val.image F.inverse.f := by
    rw [b,image_image]
    simp [Function.comp_def,F.undo]
  have u := place_clip_sub (place_inverse e) a
  refine Subset.antisymm ?_ (place_clip_sub e b)
  intro p m
  exact mem_image.mpr ⟨_,u (mem_image_of_mem _ m),F.redo p⟩

end Hex.Honey.World
