import CrestHinge
import LarkPath

/-! The marked branch accounts for 44 new cells, whether the opposite side is simple or bent. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {i j : D.Area} {t u : D.Gate} {S T : Stock}

theorem together (a : Optimal D.A 10) (e : D.Binary) (x : D.FarLeg j t) (p : x.NeutralSix)
    (y : D.JoinAt j i u) (ne : u≠t)
    (v : D.FaceSide j u S (D.wing j i u)) (z : D.FaceSide j t T x.cells)
    (g : (D.clip j).card+(D.clip i).card+44=H 10) :
    D.TwoSides j u t S T := by
  have l := (x.apart_leaf y e ne.symm).symm
  refine ⟨_,_,?_,v,z,l⟩
  obtain ⟨o,h⟩ := D.wing_size (D.trim_optimal (by decide) a u) y.count y.near y.parent
  obtain ⟨r,k⟩ := long_width a x p
  symm
  apply eq_of_subset_of_card_le
    (union_subset (union_subset (D.clip_card (D.optimal_compact (by decide) a j)).1 o) r)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨x.clear e,l.disj⟩),
    card_union_of_disjoint (D.wing_disjoint y.sep y.near y.parent),k,h,g,a.2.2.2]

theorem alongside (a : Optimal D.A 10) (b : D.Binary)
    (x : D.BentNine j t 2) (y : D.FarLeg j u) (p : y.NeutralSix)
    (ne : t≠u) (q : (D.figures j).q=6) (z : D.FaceSide j u S y.cells) :
    D.TwoSides j t u addV S := by
  have d := x.path.different_legs y b ne
  refine ⟨_,_,?_,Trio.light_face (by decide) a b x,z,d⟩
  obtain ⟨hx,lx⟩ := x.path.sizes (by decide) a
  obtain ⟨hy,ly⟩ := long_width a y p
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hx) hy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.clear b,d.disj⟩),
    card_union_of_disjoint (x.path.clear b),lx,ly,(D.clip_counts (by decide) a _).1 x.leaf,
    (D.clip_counts (by decide) a j).2.2.2 q,a.2.2.2,formula]
  decide

end Books.Reed
end Hex.Honey
