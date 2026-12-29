import TrineCells

/-! A finite certificate identifies a connected component of the
residual cells using only the colours of the original prefix. -/
namespace Hex.Honey
open Finset Frontier
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {h n m d k : ℕ} {T : QuotientData h n m d} {R : Matrix m}
  {A S : List Pt} {o p : Pt} {D : World} {x y : Fin m}

theorem region_of_list {D : World} (meets : Meets S.toFinset)
    (v : S≠[]) (b : S.toFinset ⊆ D.rest)
    (closed : Stable D.rest (· ∈ S.toFinset)) :
    ∃ i : D.Area, i.val=S.toFinset := by
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ v
  have n := List.mem_toFinset.mpr m
  refine ⟨⟨component D.rest z,mem_image_of_mem _ (b n)⟩,?_⟩
  change component D.rest z=S.toFinset
  ext q
  rw [in_component]
  refine ⟨fun g => g.2 _ closed n,fun h => ⟨b h,?_⟩⟩
  exact fun P t => fun p => meets P (fun _ u _ w => t _ (b u) _ (b w)) _ n p _ h

namespace TrineCopy
variable (a : TrineCopy T A R o D)
include a

theorem inner_cell {z : Pt} (u : z ∈ A)
    (cut : ∃ i j : I, T.block (corner z i)≠T.block (corner z j)) :
    z ∈ D.rest := by
  have g := a.inside _ (a.original u)
  refine mem_sdiff.mpr ⟨g,?_⟩
  intro m
  obtain ⟨t,h⟩ := D.terminals.at_all.mp m
  have eq (i : I) : oldBlock T D (T.block (corner z i))=t.val :=
    (a.corner_label u i).symm.trans
      (D.labelled.mp ((D.inRoom.mp (show z ∈ D.room t.val from h)).2 (has_corner z i))).2
  obtain ⟨i,j,n⟩ := cut
  exact n (a.faithful ((eq i).trans (eq j).symm))

theorem entire_region (g : ListedRegion A R T.block o S) :
    ∃ i : D.Area, i.val=S.toFinset := by
  obtain ⟨m,w,b⟩ := g
  refine region_of_list (linked_meets m) w ?_ ?_
  · intro z v
    obtain ⟨u,_,x,_⟩ := b z (List.mem_toFinset.mp v)
    exact a.inner_cell u x
  rintro z _ q e ⟨i,rfl⟩ v
  obtain ⟨_,n,_,x⟩ := b z (List.mem_toFinset.mp v)
  have d : ∀ j : I, (dir j).1≤1 := by decide +kernel
  have y := a.left _ (D.rest_sub e) (by rw [Prod.fst_add];have := d i;omega)
  rw [a.sites] at y
  have j := List.mem_toFinset.mp y
  by_contra bad
  obtain ⟨away,xr,t⟩ := x i j (fun h => bad (List.mem_toFinset.mpr h))
  let u : D.Gate := ⟨_,D.inTops.mpr ((a.extremal away).mpr xr.extreme)⟩
  exact (mem_sdiff.mp e).2 (D.terminals.at_all.mpr ⟨u,(a.room_at j).mpr t⟩)

end TrineCopy

namespace World
variable (D : World) {i : D.Area} {t : D.Gate}

theorem area_recognize (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    (i.val.card=1 → (D.figures i).q=2 ∧ (D.figures i).D=2) ∧
    (i.val.card=5 → i ∈ D.hubs) ∧
    (i.val.card=6 → (D.figures i).q=4 ∧ (D.figures i).D=2) ∧
    (i.val.card=8 → (D.figures i).q=5 ∧ (D.figures i).D=1) ∧
    (i.val.card=13 → (D.figures i).q=7 ∧ (D.figures i).D=1) := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 i
  have e : i.val.card=(D.figures i).x+(D.figures i).y+(D.figures i).z := (D.sector i).area
  rw [D.atHub]
  unfold Region.listed at z
  omega

theorem touch_by_lists {L : List Pt} (c : i.val=L.toFinset) (d : D.room t.val=S.toFinset)
    (b : ∃ z ∈ L, ∃ j : I, z+dir j ∈ S) : t ∈ D.split.neighbors i := by
  obtain ⟨z,m,j,n⟩ := b
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (adjacent_segs (D.diff i t)).mpr ⟨z,by rw [c];exact List.mem_toFinset.mpr m,
    z+dir j,by rw [d];exact List.mem_toFinset.mpr n,⟨j,rfl⟩⟩

end World
end Hex.Honey
