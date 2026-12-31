import TrioWing
import TrioTariff

/-! Three pairwise disjoint wings cover the part outside the central clip by cardinality. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Trio
open World Grow Grow.Saddle.Gauge.Trio
variable {D : World} {i j r l : D.Area} {t u v : D.Gate} {b : Bool} {n : ℕ} {S : Stock}

theorem span (a : Optimal D.A 10) (x : D.JoinAt j i t) (y : D.JoinAt j r u) (z : D.JoinAt j l v)
    (g : D.TripleRate j t u v n b)
    (f : D.FaceSide j t S (D.wing j i t)) (qy : (D.figures r).q=6) (qz : (D.figures l).q=6)
    (w : (D.clip j).card+(D.clip i).card=40) : Arrangement D j t u v S := by
  have b := D.wings_apart j x.own y.own g.ne12
  have c := D.wings_apart j x.own z.own g.ne13
  have d := D.wings_apart j y.own z.own g.ne23
  refine ⟨_,_,_,?_,f,six_face a y qy,six_face a z qz,b,c,d⟩
  obtain ⟨hx,lx⟩ := D.wing_size (D.trim_optimal (by decide) a t) x.count x.near x.parent
  obtain ⟨hy,ly⟩ := D.wing_size (D.trim_optimal (by decide) a u) y.count y.near y.parent
  obtain ⟨hz,lz⟩ := D.wing_size (D.trim_optimal (by decide) a v) z.count z.near z.parent
  have dx := D.wing_disjoint x.sep x.near x.parent
  have dy := D.wing_disjoint y.sep y.near y.parent
  have dz := D.wing_disjoint z.sep z.near z.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hx) hy) hz)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨dz,c.disj⟩,d.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,b.disj⟩),
    card_union_of_disjoint dx,lx,ly,lz,w,(D.clip_counts (by decide) a r).2.2.2 qy,
    (D.clip_counts (by decide) a l).2.2.2 qz,a.2.2.2,formula]
  decide

end Books.Trio
end Hex.Honey
