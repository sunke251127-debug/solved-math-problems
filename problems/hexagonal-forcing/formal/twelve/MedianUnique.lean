import MedianPatch
import TreeIntrinsic

/-! Uniqueness does not assume disjointness of the visible contact pairs at a shared terminal. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem off_other_clip (h : i≠j) : Disjoint i.val (D.clip j) := by
  apply disjoint_left.mpr
  intro p x y
  have v : p ∈ j.val := by
    rcases D.before_clip y with w|⟨q,u,d⟩
    · exact w
    exact extend_zone (D:=D) u (zone_sub i x) d
  exact disjoint_left.mp ((regions D.rest).sep h)
    (mem_verts.mpr ⟨_,x,mem_corners.mpr ⟨0,rfl⟩⟩)
    (mem_verts.mpr ⟨_,v,mem_corners.mpr ⟨0,rfl⟩⟩)

theorem balanced_unique (a : Buffered D.A (D.clip i)) (b : Buffered D.A (D.clip j)) : i=j := by
  by_contra h
  obtain ⟨_,V,s,t,r,z⟩ := b i.val ((zone_sub i).trans D.rest_sub)
    ((regions D.rest).non i) ((regions D.rest).link i) (D.off_other_clip h)
  have d : Disjoint V (D.clip i) := by
    apply disjoint_left.mpr
    intro p x y
    rcases D.before_clip y with w|⟨q,v,g⟩
    · exact z p w p x (.inl rfl)
    exact z q v p x (.inr g)
  have f := (a V s (card_pos.mp (by omega)) t d).1
  omega

end Hex.Honey.World
