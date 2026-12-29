import RootGrowth

/-! Degrees, leaves and direct leaves are read off from the multiplicities in any complete growth order. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {D : World} {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}
variable {U V W : Finset D.Area} {p x y z : D.Area} {L : List D.Area}
namespace Growth
variable (w : Growth r (D.hubSet r) (D.sinkSet r) L)
include w

theorem arrivals (i : D.Area) : (D.upstream i).card=
    (if i ∈ D.sinkSet r then 1 else 0)+L.count i := by
  rw [← w.count]
  congr 1
  ext j
  rw [mem_filter,w.root.reverse_flow,mem_insert]
  exact ⟨fun h => ⟨(w.root.on_arrow h).1,h⟩,And.right⟩

theorem root_degree : (D.joint r).card=L.count r+(D.downstream r).card := by
  rw [← (D.joint_degree r).1,w.arrivals]
  simp [D.in_sinkSet]

theorem all_tips : D.tipSet r=D.sinkSet r \ L.toFinset := by
  ext i
  rw [tipSet,mem_filter,mem_sdiff,List.mem_toFinset]
  apply and_congr_right
  intro m
  rw [← (D.joint_degree i).1,w.root.sink_out m,card_empty,add_zero,
    w.arrivals,if_pos m,← List.count_eq_zero]
  omega

theorem first_tips : D.firstTips r=D.downstream r \ L.toFinset := by
  rw [firstTips,w.all_tips]
  ext i
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨w.root.root_out t.1,t.2⟩,t.1⟩⟩

theorem code : D.rootData r =
    ((D.figures r).q,L.count r+(D.downstream r).card,
      (D.sinkSet r \ L.toFinset).card,(D.downstream r \ L.toFinset).card) := by
  rw [rootData,w.root_degree,w.all_tips,w.first_tips]

end Growth

end Hex.Honey.World
