import ClipBalance
import Affine

/-! A lattice chart acts on the actual vertices, including when a symmetry
interchanges the two colour classes. -/
namespace Hex.Honey.Chart
open Finset
variable {c : Bool} (F : Chart c) {A : Finset Pt} {v u : V} {p q : Pt} {i : I}

def startIndex (b : Bool) : I := if b then 0 else 5
theorem reference (v : V) : corner v.2 (startIndex v.1)=v := by
  rcases v with ⟨b,x⟩
  change moved x (tip (startIndex b))=(b,x)
  rw [show ∀ b, tip (startIndex b)=(b,0) by decide +kernel]
  exact Prod.ext rfl (add_zero x)

def point (v : V) := corner (F.f v.2) (F.a (startIndex v.1))

theorem triple_map (p : Pt) (i : I) :
    (adj3 p i).image F.f=adj3 (F.f p) (F.a i) := by
  simp only [adj3,image_insert,image_singleton,← F.move]
  rcases F.angle i with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,pair_comm (F.f p+dir (F.a i+1))]

def star3 (v : V) := adj3 v.2 (startIndex v.1)
theorem star3_iff : p ∈ star3 v ↔ v ∈ Honey.corners p := by
  conv => rhs;rhs;rw [← reference v]
  rw [corner_cell]
  simp [star3,adj3]

theorem star3_at (p : Pt) (i : I) : star3 (corner p i)=adj3 p i := by
  ext q
  rw [star3_iff,corner_cell]
  simp [adj3]

theorem star3_inj : Function.Injective star3 := by
  intro a b e
  let p := a.2
  have h : a ∈ Honey.corners p := mem_corners.mpr ⟨_,reference a⟩
  have w : b ∈ Honey.corners p := star3_iff.mp (e ▸ star3_iff.mpr h)
  obtain ⟨i,x⟩ := mem_corners.mp h
  obtain ⟨j,y⟩ := mem_corners.mp w
  rw [← x,← y]
  apply congrArg (corner p)
  rw [← x,← y,star3_at,star3_at] at e
  have g (u) (r : p+dir u ∈ adj3 p j) : u=j ∨ u=j+1 := by
    have n : p+dir u ≠ p := (Adj.ne (show Adj p (p+dir u) from ⟨_,rfl⟩)).symm
    simpa [adj3,n,dir_inj.eq_iff] using r
  have l := g i (by rw [← e];simp [adj3])
  have r := g (i+1) (by rw [← e];simp [adj3])
  exact (show ∀ i j : I, (i=j ∨ i=j+1) → (i+1=j ∨ i+1=j+1) → i=j by decide +kernel) _ _ l r

theorem star3_image (v) : star3 (F.point v)=(star3 v).image F.f := by
  rw [point,star3_at,star3,F.triple_map]

theorem point_corner (p : Pt) (i : I) :
    F.point (corner p i)=corner (F.f p) (F.a i) := by
  apply star3_inj
  rw [F.star3_image,star3_at,star3_at,F.triple_map]

theorem point_inj : Function.Injective F.point := by
  intro a b h
  apply star3_inj
  have e := congrArg star3 h
  rw [F.star3_image,F.star3_image] at e
  exact image_injective F.inj e

theorem point_tint (v : V) : (F.point v).1=if v.1 then !c else c := by
  rw [← reference v,F.point_corner,corner_tint,F.shade,corner_tint]

theorem corners_image (p : Pt) : (Honey.corners p).image F.point=Honey.corners (F.f p) := by
  ext v
  rw [mem_image,mem_corners]
  constructor
  · rintro ⟨u,m,rfl⟩
    obtain ⟨i,rfl⟩ := mem_corners.mp m
    exact ⟨_,(F.point_corner ..).symm⟩
  rintro ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := F.corners j
  exact ⟨_,has_corner p i,F.point_corner ..⟩

theorem verts_image (A : Finset Pt) : (verts A).image F.point=verts (A.image F.f) := by
  ext v
  rw [mem_image,mem_verts]
  constructor
  · rintro ⟨u,m,rfl⟩
    obtain ⟨p,a,g⟩ := mem_verts.mp m
    exact ⟨_,mem_image_of_mem _ a,F.corners_image p ▸ mem_image_of_mem F.point g⟩
  rintro ⟨q,m,g⟩
  obtain ⟨p,a,rfl⟩ := mem_image.mp m
  rw [← F.corners_image] at g
  obtain ⟨u,b,rfl⟩ := mem_image.mp g
  exact ⟨_,mem_verts.mpr ⟨_,a,b⟩,rfl⟩

theorem half_map (A : Finset Pt) (b : Bool) :
    half (A.image F.f) (if b then !c else c)=half A b := by
  rw [half,← F.verts_image,colour,filter_image,card_image_of_injective _ F.point_inj]
  apply congrArg Finset.card
  refine filter_congr fun v _ => ?_
  rw [F.point_tint]
  cases b <;> cases c <;> cases v.1 <;> decide

theorem balanced_image (A : Finset Pt) : Balanced (A.image F.f) ↔ Balanced A := by
  have t := F.half_map A true
  have w := F.half_map A false
  unfold Balanced
  rw [← t,← w]
  cases c
  · rfl
  · exact eq_comm

end Hex.Honey.Chart
