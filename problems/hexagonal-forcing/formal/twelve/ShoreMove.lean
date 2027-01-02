import ShoreCensus

/-! The detached cell sets and their pins commute with all twelve grid orientations. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

theorem Flag.move (e : Flag p U) (F : Chart c) : Flag (F.f p) (U.image F.f) := by
  obtain ⟨X,v,⟨x,m,d⟩,u,h,s,l,G,q,r⟩ := e
  refine ⟨X.image F.f,image_subset_image v,⟨_,mem_image_of_mem F.f m,F.adj d⟩,u,h,
    ?_,_,F.comp G,?_,?_⟩
  · rw [← image_insert]
    exact image_subset_image s
  · rw [q,image_image]
    rfl
  rw [← image_insert,spots_image,r,image_image]
  rfl

theorem Side.move (e : Side A p U) (F : Chart c) :
    Side (A.image F.f) (F.f p) (U.image F.f) := by
  refine ⟨image_subset_image e.sub,mem_image_of_mem F.f e.pin,?_,
    image_connected F e.link,?_,e.flag.move F⟩
  · rintro h
    obtain ⟨u,i,z⟩ := mem_image.mp h
    exact e.away (F.inj z ▸ i)
  intro x i y j d l
  obtain ⟨x,r,rfl⟩ := mem_image.mp i
  obtain ⟨y,m,rfl⟩ := mem_image.mp j
  exact congrArg F.f (e.edge _ r _ m (chart_back F d) (fun w => l (mem_image_of_mem _ w)))

theorem read_move (A : Finset Pt) (m : ℕ) (F : Chart c) :
    read (A.image F.f) m=(read A m).image (fun U => U.image F.f) := by
  ext X
  constructor
  · intro h
    obtain ⟨n,p,s⟩ := mem_read.mp h
    have t := s.move F.inverse
    rw [F.unimage] at t
    exact mem_image.mpr ⟨_,mem_read.mpr ⟨(card_image_of_injective _ F.inverse.inj).trans n,_,t⟩,
      F.recover _⟩
  rintro h
  obtain ⟨U,r,rfl⟩ := mem_image.mp h
  obtain ⟨v,p,t⟩ := mem_read.mp r
  exact mem_read.mpr ⟨(card_image_of_injective _ F.inj).trans v,_,t.move F⟩

end Shores

end Hex.Honey
