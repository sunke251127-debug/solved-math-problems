import TideSpot

/-! The contacts indexing each coefficient of the directed histogram are in bijection with the actual cell sets. Choosing either touched cell in a terminal yields the same component. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A B : Finset Pt} {g h : Pose} {k : ℕ}

namespace Shores
open World Grow.Rooms Pendants
variable {D E : World} {p q x y z : Pt} {U V X Y S T : Finset Pt} {c : Bool} {F : Chart c}

open Books.Sections

abbrev Anchor := Finset Pt × Pt

noncomputable def detach (A : Finset Pt) (r : Anchor) := basin A r.1 r.2

noncomputable def anchors (A : Finset Pt) :=
  (A.powerset ×ˢ A).filter (fun r => Contact A r.1 r.2)

theorem anchor_iff {r : Anchor} : r ∈ anchors A ↔ Contact A r.1 r.2 := by
  rw [anchors,mem_filter,mem_product,mem_powerset]
  refine ⟨And.right,fun b => ⟨⟨?_,(mem_inter.mp b.2).1⟩,b⟩⟩
  obtain ⟨⟨_,_,h⟩,_⟩ := b
  exact h.1

theorem Contact.component (hk : 3≤k) (a : Optimal D.A k)
    (c : Contact D.A X p) (w : x ∈ X) :
    _root_.Hex.Honey.component (D.A.erase p) x=basin D.A X p := by
  obtain ⟨i,t,rfl,h⟩ := c.recover hk a
  apply (h.side hk a).component_eq
  obtain ⟨_,_,R,S,g,z⟩ := h
  exact z ▸ D.shore_ends g w

theorem detach_inj (hk : 3≤k) (a : Optimal D.A k) :
    Set.InjOn (detach D.A) ↑(anchors D.A) := by
  rintro ⟨X,p⟩ u ⟨Y,q⟩ v eq
  obtain ⟨i,t,rfl,x⟩ := (anchor_iff.mp u).recover hk a
  obtain ⟨j,w,rfl,y⟩ := (anchor_iff.mp v).recover hk a
  change basin D.A (D.room t.val) p=basin D.A (D.room w.val) q at eq
  rw [← eq] at y
  have e : p=q := (x.side hk a).pin_eq (y.side hk a)
  subst q
  have f := (x.unique y).2
  subst w
  rfl

theorem indexed (hk : 3≤k) (a : Optimal D.A k) (m : ℕ) :
    ((anchors D.A).filter (fun r => (detach D.A r).card=m)).image (detach D.A)=read D.A m := by
  ext U
  rw [mem_image,mem_read]
  constructor
  · rintro ⟨⟨X,p⟩,z,rfl⟩
    obtain ⟨h,w⟩ := mem_filter.mp z
    obtain ⟨i,t,_,v⟩ := (anchor_iff.mp h).recover hk a
    exact ⟨w,p,v.side hk a⟩
  rintro ⟨n,p,s⟩
  obtain ⟨i,t,h⟩ := (side_iff hk a).mp s
  have e : detach D.A (D.room t.val,p)=U := h.basin_eq hk a
  exact ⟨_,mem_filter.mpr ⟨anchor_iff.mpr (h.contact hk a),by rw [e,n]⟩,e⟩

theorem indexed_count (hk : 3≤k) (a : Optimal D.A k) (m : ℕ) :
    ((anchors D.A).filter (fun r => (detach D.A r).card=m)).card=tally D m := by
  rw [← exact_count hk a,← indexed hk a,card_image_iff.mpr]
  exact (detach_inj hk a).mono (fun _ h => (mem_filter.mp h).1)

end Shores

end Hex.Honey
