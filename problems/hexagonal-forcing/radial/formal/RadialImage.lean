import RadialLoads

/-! Distance, basin size and the marked side of a cut are independent of the pose of a ray. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Radial
open World Grow.Rooms Shores Harbors
variable {A B X Y K U : Finset Pt} {D : World} {k m n : ℕ}
  {x y o p q : Pt} {g : Pose}
variable {c : Bool} (F : Chart c)

theorem in_image_iff : F.f p ∈ A.image F.f ↔ p ∈ A := by
  constructor
  · intro h
    obtain ⟨v,t,z⟩ := mem_image.mp h
    exact F.inj z ▸ t
  exact mem_image_of_mem _

theorem carry_gap (b : Apart A X) : Apart (A.image F.f) (X.image F.f) := by
  intro p e q u y
  obtain ⟨i,d,rfl⟩ := mem_image.mp e
  obtain ⟨j,k,rfl⟩ := mem_image.mp u
  exact b _ d _ k (y.imp (fun i => F.inj i) (fun r => F.reflect r))

theorem window_forward (h : X ∈ windows A) : X.image F.f ∈ windows (A.image F.f) := by
  obtain ⟨u,t,s,_,G,p,q⟩ := win.mp h
  refine win.mpr ⟨_,t,image_subset_image s,_,F.comp G,?_,?_⟩
  · rw [p,image_image]
    rfl
  rw [spots_image,q,image_image]
  rfl

theorem adjacent_path (l : linkedIn A x y) :
    linkedIn (A.image F.f) (F.f x) (F.f y) := by
  intro P s
  exact l (P ∘ F.f) (fun _ i _ j d =>
    s _ (mem_image_of_mem _ i) _ (mem_image_of_mem _ j) (F.adj d))

theorem carry_component (A : Finset Pt) (p : Pt) :
    component (A.image F.f) (F.f p)=(component A p).image F.f := by
  ext y
  obtain ⟨x,rfl⟩ := F.onto y
  rw [in_image_iff,in_component,in_component,in_image_iff]
  refine and_congr_right fun _ => ⟨?_,adjacent_path F⟩
  intro h
  have a := adjacent_path F.inverse h
  rwa [F.unimage,F.undo,F.undo] at a

theorem carry_basin (A X : Finset Pt) (p : Pt) :
    basin (A.image F.f) (X.image F.f) (F.f p)=(basin A X p).image F.f := by
  have h : (A.image F.f).erase (F.f p)=(A.erase p).image F.f := by
    ext y
    obtain ⟨x,rfl⟩ := F.onto y
    rw [in_image_iff,mem_erase,mem_erase,in_image_iff,F.inj.ne_iff]
  ext y
  obtain ⟨x,rfl⟩ := F.onto y
  rw [in_image_iff,basin,basin,mem_biUnion,mem_biUnion,h]
  constructor
  · rintro ⟨_,m,r⟩
    obtain ⟨t,s,rfl⟩ := mem_image.mp m
    rw [carry_component,in_image_iff] at r
    exact ⟨t,s,r⟩
  rintro ⟨t,s,r⟩
  refine ⟨_,mem_image_of_mem F.f s,?_⟩
  rwa [carry_component,in_image_iff]

theorem carry_away (A : Finset Pt) (o : Pt) :
    away (A.image F.f) (F.f o)=(away A o).image (fun X => X.image F.f) := by
  ext T
  rw [away,away,mem_filter,mem_image]
  constructor
  · rintro ⟨m,r⟩
    have h := window_forward F.inverse m
    rw [F.unimage] at h
    refine ⟨_,mem_filter.mpr ⟨h,?_⟩,F.recover _⟩
    intro a
    have e := mem_image_of_mem F.f a
    rw [F.recover] at e
    exact r e
  rintro ⟨U,y,rfl⟩
  obtain ⟨p,d⟩ := mem_filter.mp y
  exact ⟨window_forward F p,fun r => d ((in_image_iff F).mp r)⟩

theorem carry_bank (A : Finset Pt) (o : Pt) (w : ℕ) (t : Gauge) :
    bank (A.image F.f) (F.f o) [(F.f o,w)] t=bank A o [(o,w)] t := by
  have inj : Function.Injective (fun X : Finset Pt => X.image F.f) := by
    intro U V h
    have a := congrArg (fun X : Finset Pt => X.image F.inverse.f) h
    simpa only [F.unimage] using a
  rw [bank,bank,carry_away,sum_image inj.injOn]
  refine sum_congr rfl fun X _ => congrArg t ?_
  apply Multiset.ext.mpr
  intro m
  rw [panel,panel,spots_image,count_map,count_map,sum_image F.inj.injOn]
  refine sum_congr rfl fun p _ => ?_
  rw [carry_basin,card_image_of_injective _ F.inj]
  simp only [charge,in_image_iff]

end Radial
end Hex.Honey
