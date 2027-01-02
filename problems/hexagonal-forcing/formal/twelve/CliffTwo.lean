import CliffTiny
import ReedVenue
import FarTiles
import Tails2
import Tails6

/-! Read the unique two-port internal area at both sockets. Its two caps face opposite directions in a chart anchored at the first contact. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace World.FarLeg
open Grow
variable {D : World} {j : D.Area} {t : D.Gate} {S : Stock}

theorem tiny_inner (x : D.FarLeg j t) (a : Optimal D.A 10)
    (two : (D.figures x.hub).q=2) (six : (D.figures x.tip).q=6)
    (v : PathFringe cliffTiny ((0,0),0) ((0,0),3) S add6) :
    x.Represents S := by
  have hk : 3≤10 := by decide
  have c := D.optimal_compact hk a x.hub
  obtain ⟨F,r⟩ := D.dock_exists c x.inside
  have b := D.front_pair c r
  obtain ⟨L,f,u⟩ := D.two_leaf hk a (t:=t) two F r
  have l : L=twig := by simpa [branch2] using f
  subst L
  have e : D.clip x.hub=cliffTiny.toFinset.image F.f := by
    rw [← D.body_cap x.inside,u,b,← image_union,
      show twig.toFinset ∪ basePair.toFinset=cliffTiny.toFinset by decide +kernel]
  have p : D.Display x.hub t F ((0,0),0) := by
    refine ⟨(D.sector x.hub).tag_eq.mpr ⟨r.pos,r.tag⟩,?_⟩
    rw [b,show basePair=(Seat.cap ((0,0),0)) by decide +kernel]
  have q : D.Display x.hub x.post F ((0,0),3) := by
    have loc := x.edge.parent
    have o : (D.sector x.hub).sight x.post =
        (Seat.cap ((0,0),3)).toFinset.image F.f := by
      apply eq_of_subset_of_card_le
      · intro z m
        have n := (mem_filter.mp m).1
        have free : z ∉ (D.sector x.hub).sight t := fun h =>
          disjoint_left.mp (apart_cells (D.terminals.sep x.distinct)) (mem_filter.mp h).1 n
        have z' : z ∈ D.branchBody x.hub t :=
          mem_sdiff.mpr ⟨D.sight_in_clip loc m,free⟩
        rw [u] at z'
        obtain ⟨w,h,rfl⟩ := mem_image.mp z'
        have l : w≠(0,0) := fun k => disjoint_left.mp
          ((D.sector x.hub).apart x.post) (k.symm ▸ r.pos) n
        exact mem_image_of_mem _ ((show ∀ u ∈ twig.toFinset,
          u≠(0,0) → u ∈ (Seat.cap ((0,0),3)).toFinset by decide +kernel) _ h l)
      rw [card_image_of_injective _ F.inj,((D.sector x.hub).sight_pair c loc).2]
      decide +kernel
    refine ⟨?_,o⟩
    have v : F.f (-1,0) ∈ (D.sector x.hub).sight x.post :=
      o.symm ▸ mem_image_of_mem F.f (show ((-1,0):Pt) ∈ (Seat.cap ((0,0),3)).toFinset
        by decide +kernel)
    exact in_contact.mpr ⟨r.pos,_,(mem_filter.mp v).1,F.adj (show Adj (0,0) (-1,0)
      by decide +kernel)⟩
  exact x.by_fringe hk a (six_leaf D hk a x.edge.own six) add6_checked e p q v

end World.FarLeg
end Hex.Honey
