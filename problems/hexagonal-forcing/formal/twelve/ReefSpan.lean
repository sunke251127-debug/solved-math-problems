import ReefThird
import ReedVenue
import TrioSpan
import ShortFork

/-! Area 22+5+22+35 is exact, so the two leaf wings, one bent wing and the clip exhaust the entire board. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {j r l : D.Area} {t u v : D.Gate}

theorem attached24 (a : Optimal D.A 10) (e : D.Binary) (x : D.BentNine j t 6)
    (y : D.JoinAt j r u) (z : D.JoinAt j l v) (g : D.TripleRate j t u v 2 false)
    (q : (D.figures j).q=6) (qy : (D.figures r).q=6) (qz : (D.figures l).q=2) :
    Reef.Attached D j t u v := by
  have b := x.leaf_clear e y g.ne12.symm
  have c := x.leaf_clear e z g.ne13.symm
  have d := D.wings_apart j z.own y.own g.ne23.symm
  have f : D.FaceSide j v add2 (D.wing j l v) :=
    D.leaf_side (D.trim_optimal (by decide) a v) z (D.two_leaf (by decide) a qz) add2_checked
  refine ⟨_,_,_,?_,full_face a e x,Trio.six_face a y qy,f,c,d,b⟩
  obtain ⟨hx,lx⟩ := x.path.sizes (by decide) a
  obtain ⟨hy,ly⟩ := D.wing_size (D.trim_optimal (by decide) a u) y.count y.near y.parent
  obtain ⟨hz,lz⟩ := D.wing_size (D.trim_optimal (by decide) a v) z.count z.near z.parent
  have dx := x.path.clear e
  have dy := D.wing_disjoint y.sep y.near y.parent
  have dz := D.wing_disjoint z.sep z.near z.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hz) hy) hx)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨dx,c.disj⟩,b.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,d.disj⟩),
    card_union_of_disjoint dz,lx,ly,lz,(D.clip_counts (by decide) a j).2.2.2 q,
    (D.clip_counts (by decide) a r).2.2.2 qy,(D.clip_counts (by decide) a l).1 qz,
    (D.clip_counts (by decide) a _).2.2.2 x.leaf,a.2.2.2,formula]
  decide

end Books.Reed
end Hex.Honey
