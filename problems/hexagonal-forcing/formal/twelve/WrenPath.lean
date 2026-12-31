import LarkPath
import TrioSeventeen

/-! The shared eight-port centre of types 10 and 19. The two bent branches may have different end fees. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Books.Reed
open World Grow Grow.Saddle.Gauge
variable {D : World} {j : D.Area} {t u : D.Gate}

theorem full_eight (a : Optimal D.A 10) (w : state D j=(15,2,0,8,0)) :
    4≤D.target j ∧ (D.figures j).q=8 ∧ (D.clip j).card=31 ∧ Within grid8 (D.clip j) := by
  obtain ⟨⟨q,d,v⟩,z⟩ := read_plate a w
  have f := D.region_list (by decide) a.2.2.1 a.2.2.2 j
  unfold Region.listed at f
  have g := D.optimal_compact (by decide) a j
  have r : (D.sector j).core.card=(D.figures j).z := (D.sector j).bare_card g
  unfold gap at v
  exact ⟨by omega,q,z,D.matched_rim g (by omega) q d level7 gridRun8⟩

theorem paired_six (a : Optimal D.A 10) (b : D.Binary)
    (x : D.BentNine j t 2) (y : D.BentNine j u 6)
    (ne : t≠u) (n : (D.clip j).card=31) :
    D.TwoSides j t u addV addW := by
  have d := x.path.separate y.path b ne
  refine ⟨_,_,?_,Trio.light_face (by decide) a b x,full_face a b y,d⟩
  obtain ⟨hx,lx⟩ := x.path.sizes (by decide) a
  obtain ⟨hy,ly⟩ := y.path.sizes (by decide) a
  symm
  apply eq_of_subset_of_card_le (union_subset (union_subset
    (D.clip_card (D.optimal_compact (by decide) a j)).1 hx) hy)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨y.path.clear b,d.disj⟩),
    card_union_of_disjoint (x.path.clear b),lx,ly,(D.clip_counts (by decide) a _).1 x.leaf,
    (D.clip_counts (by decide) a _).2.2.2 y.leaf,n,a.2.2.2,formula]
  decide

end Books.Reed
end Hex.Honey
