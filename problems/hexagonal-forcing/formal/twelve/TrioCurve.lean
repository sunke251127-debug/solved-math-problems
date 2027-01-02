import TrioSpan
import NinthBendCover
import ShoreNear

/-! A 13-cell hub followed by the smallest leaf occupies 18 cells off the centre. Its distinguished contact and the two ordinary wings determine an entire ten-optimum. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Trio
open World Grow Grow.Saddle.Gauge.Trio
variable {D : World} {i j r l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem light_face (hk : 3≤k) (a : Optimal D.A k) (b : D.Binary) (x : D.BentNine j t 2) :
    D.FaceSide j t addV x.path.cells := by
  refine ⟨x.path.away b,fun _ _ _ e => ?_⟩
  exact x.path.in_frame b (D.trim_optimal hk a t) e
    (x.path.represents hk a (D.two_leaf hk a x.leaf) add2_checked spurV) addV_checked

theorem spanV (a : Optimal D.A 10) (b : D.Binary) (x : D.BentNine j t 2)
    (y : D.JoinAt j r u) (z : D.JoinAt j l v) (g : D.TripleRate j t u v 2 false)
    (q : (D.figures j).q=6) (qy : (D.figures r).q=6) (qz : (D.figures l).q=6) :
    Arrangement D j t u v addV := by
  have c := x.leaf_clear b y g.ne12.symm
  have e := x.leaf_clear b z g.ne13.symm
  have d := D.wings_apart j y.own z.own g.ne23
  refine ⟨_,_,_,?_,light_face (by decide) a b x,six_face a y qy,six_face a z qz,
    c.symm,e.symm,d⟩
  obtain ⟨hx,lx⟩ := x.path.sizes (by decide) a
  obtain ⟨hy,ly⟩ := D.wing_size (D.trim_optimal (by decide) a u) y.count y.near y.parent
  obtain ⟨hz,lz⟩ := D.wing_size (D.trim_optimal (by decide) a v) z.count z.near z.parent
  have dy := D.wing_disjoint y.sep y.near y.parent
  have dz := D.wing_disjoint z.sep z.near z.parent
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hx) hy) hz)
  have h := D.clip_counts (by decide) a
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨dz,e.symm.disj⟩,d.disj⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,c.symm.disj⟩),
    card_union_of_disjoint (x.path.clear b),lx,ly,lz,(h _).1 x.leaf,
    (h _).2.2.2 q,(h _).2.2.2 qy,(h _).2.2.2 qz,a.2.2.2,formula]
  decide

end Books.Trio
end Hex.Honey
