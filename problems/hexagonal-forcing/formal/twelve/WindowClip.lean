import WindowArea
import ClipBorder

/-! Every one-step neighbourhood of an old region lies in the corresponding new clip. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

variable {p q : Pt} {E : World}

theorem near_in_clip (v : p ∈ i.val) (m : q ∈ D.A) (g : Adj p q) :
    q ∈ D.clip i := by
  rcases D.cell_split m with ⟨j,x⟩|⟨t,y⟩
  · exact mem_union_left _ (extend_zone (D:=D) v (zone_sub j x) g)
  have u := (D.split.at_i i t).mpr ((D.split.adj _ _).mpr ⟨p,v,q,y,g⟩)
  exact mem_union_right _ ((D.sector i).in_visible.mpr ⟨_,u,in_contact.mpr ⟨y,p,v,g.symm⟩⟩)

theorem before_clip (m : p ∈ D.clip i) : p ∈ i.val ∨ ∃ q ∈ i.val, Adj q p := by
  rcases mem_union.mp m with h|h
  · exact .inl h
  obtain ⟨_,_,s⟩ := (D.sector i).in_visible.mp h
  obtain ⟨_,q,b,g⟩ := in_contact.mp s
  exact .inr ⟨q,b,g.symm⟩

theorem window_clip (z : StateWindow D.patch E.patch) (i : D.Area) :
    ∃ j : E.Area, D.clip i ⊆ E.clip j := by
  obtain ⟨j,s⟩ := window_area z i
  refine ⟨j,?_⟩
  intro p m
  rcases mem_union.mp m with h|h
  · exact mem_union_left _ (s h)
  obtain ⟨t,_,u⟩ := (D.sector i).in_visible.mp h
  obtain ⟨r,q,b,g⟩ := in_contact.mp u
  exact E.near_in_clip (s b) (window_sub z (D.room_sub t.val r)) g.symm

theorem sub_optimum (z : StateWindow D.patch E.patch) (a : Optimal D.A k)
    (l : 2≤k) (h : k≤4) : ∃ j : E.Area, D.A ⊆ E.clip j := by
  obtain ⟨i,_,_,_,_,e⟩ := D.first_clip l h a.2.2.1 a.2.2.2
  obtain ⟨j,s⟩ := D.window_clip z i
  exact ⟨j,e ▸ s⟩

end Hex.Honey.World
