import SixReduction

/-! Invariance of the eleven intrinsic types and exact coverage,
given the single-region part of the classification. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace World
variable (D : World)

theorem six_stock (s : SingleSix) (a : Optimal D.A 6) (v : SixLabel) (p : D.SixKind v) :
    Within v.stock D.A := by
  by_cases ne : v=.solo
  · subst v
    exact s D a p
  exact D.six_multi_kind a v ne p

theorem six_kind_iff_of (s : SingleSix) (a : Optimal D.A 6) (v : SixLabel) :
    D.SixKind v ↔ Within v.stock D.A := by
  refine ⟨D.six_stock s a v,fun h => ?_⟩
  obtain ⟨w,u⟩ := D.six_kind a
  exact (six_label_unique (D.six_stock s a w u) h) ▸ u

theorem six_same_of (s : SingleSix) {E : World} (a : Optimal D.A 6)
    (e : Congruent D.A E.A) (v : SixLabel) :
    D.SixKind v ↔ E.SixKind v := by
  rw [D.six_kind_iff_of s a,E.six_kind_iff_of s (e.convey a)]
  exact ⟨fun y => y.change e,fun y => y.change e.symm⟩

end World
namespace Grow

theorem has_six_label_of (s : SingleSix) {A : Finset Pt} :
    Optimal A 6 ↔ ∃! v : SixLabel, Within v.stock A := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨M,m⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
    obtain ⟨v,p⟩ := D.six_kind a
    have y := D.six_stock s a v p
    exact ⟨v,y,fun _ h => six_label_unique h y⟩
  rintro ⟨v,h,_⟩
  exact sixAll_valid.optimal (v.in_all h)

end Grow
end Hex.Honey
