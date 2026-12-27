import OctCover
import OctKeys
import ClassCount
import KeyPartition

/-! All order-eight optimal systems. Uniqueness includes reflection.
The sublist sizes count actual congruence classes, and the sublist
of a given hexagonal system is independent of its perfect matching. -/
namespace Hex.Honey
open Finset Grow
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace Grow

theorem oct_sizes : octH.length=1188 ∧ octA.length=167 ∧ octB.length=71 ∧
    octC.length=323 ∧ octD.length=20 ∧ octE.length=332 ∧
    octMiddle.length=913 ∧ octAll.length=2101 := by
  rw [octH_valid.size,octA_valid.size,octB_valid.size,octC_valid.size,octD_valid.size,
    octE_valid.size,octMiddle_valid.size,octAll_valid.size]
  exact oct_counts

theorem complete8 : Catalogue octAll 8 2101 :=
  octAll_valid.complete oct_different oct_counts.2.2.2.2.2.2.2 cover8

theorem N_eight : N 8=2101 := complete8.number

theorem oct_labels : KeyPartition OctLabel.stock [.hub,.a,.b,.c,.d,.e] keys8All := by
  have h := KeyPartition.one OctLabel.stock .hub octH_valid
  have a := KeyPartition.one OctLabel.stock .a octA_valid
  have b := KeyPartition.one OctLabel.stock .b octB_valid
  have c := KeyPartition.one OctLabel.stock .c octC_valid
  have d := KeyPartition.one OctLabel.stock .d octD_valid
  have e := KeyPartition.one OctLabel.stock .e octE_valid
  exact h.add ((((a.add b).add c).add d).add e)

theorem label_unique {A : Finset Pt} {v w : OctLabel}
    (x : Within v.stock A) (y : Within w.stock A) : v=w :=
  oct_labels.unique oct_different _ (by cases v <;> decide) _ (by cases w <;> decide) _ x y

theorem has_label {A : Finset Pt} : Optimal A 8 ↔ ∃! v : OctLabel, Within v.stock A := by
  refine ⟨fun a => ?_,?_⟩
  · obtain ⟨M,m⟩ := a.2.1
    let D : World := ⟨A,M,flat_iff_holeFree.mpr a.1,m⟩
    obtain ⟨r,g,_⟩ := D.unique_gap (n:=1) a
    obtain ⟨v,p⟩ := D.oct_kind a g
    have y := D.oct_stock a g v p
    exact ⟨v,y,fun _ h => label_unique h y⟩
  rintro ⟨v,h,_⟩
  exact octAll_valid.optimal (v.in_list h)

end Grow

namespace World
variable (D : World) {r : D.Area}

theorem oct_kind_iff (a : Optimal D.A 8) (g : D.gap r=1) (v : OctLabel) :
    D.OctKind r v ↔ Within v.stock D.A := by
  refine ⟨D.oct_stock a g v,fun h => ?_⟩
  obtain ⟨w,u⟩ := D.oct_kind a g
  exact (label_unique (D.oct_stock a g w u) h) ▸ u

theorem oct_same {E : World} {s : E.Area} (a : Optimal D.A 8) (g : D.gap r=1)
    (e : Congruent D.A E.A) (d : E.gap s=1) (v : OctLabel) :
    D.OctKind r v ↔ E.OctKind s v := by
  rw [D.oct_kind_iff a g,E.oct_kind_iff (e.convey a) d]
  exact ⟨fun y => y.change e,fun y => y.change e.symm⟩

theorem oct_hub_iff (a : Optimal D.A 8) : D.hubs.card=1 ↔ Within octH D.A := by
  obtain ⟨r,g,_⟩ := D.unique_gap (n:=1) a
  have e := D.oct_kind_iff a g .hub
  change (D.figures r).q=8 ↔ Within octH D.A at e
  rw [← e]
  rcases (D.order_eight a g).2.2.2 with ⟨q,b⟩|⟨q,b,_⟩
  · exact iff_of_true b q
  rw [b,card_empty];omega

end World
end Hex.Honey
