import MirrorFixed
import MatchScreen

/-! For a six-port center the centroid test singles out one of the five clipped shapes. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

theorem clip_centered (B : List Pt) :
    B ∈ Grow.matchList →
    ∀ x ∈ B, baryVector B.toFinset x=0 → B=best3_3 ∧ x=(5,5) := by
  unfold Grow.matchList bests3
  intro m
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl|rfl|rfl|rfl)|rfl <;> decide +kernel

variable {D}

theorem ThirdTurn.six_center (p : D.ThirdTurn)
    (hk : 3≤k) (a : Optimal D.A k) (b : p.areaMap i=i) (z : (D.figures i).q=6) :
    ∃ c, ∃ F : Chart c, best3_3.toFinset.image F.f=D.clip i ∧
      p.g.map (F.f (5,5))=F.f (5,5) := by
  obtain ⟨x,m,h⟩ := p.fixed_cell hk a b
  have u := p.area i
  rw [b] at u
  have t : D.clip i=(D.clip i).image p.g.map := by
    rw [← funext p.g.action]
    exact place_clip_eq p.keep u
  have y := p.turn.bary_zero t h
  obtain ⟨L,w,c,F,e⟩ := match_six (D.optimal_compact hk a i) z (p.no_defect hk a i)
  have s : x ∈ D.clip i := mem_union_left _ ((D.sector i).csub m)
  rw [e] at s y
  obtain ⟨v,j,rfl⟩ := mem_image.mp s
  have n : baryVector L.toFinset v=0 := by
    obtain ⟨g,f⟩ := F.poses
    rw [f,g.bary] at y
    exact g.injective (sub_eq_zero.mp (show g.map (baryVector L.toFinset v)-g.map 0=0 from y))
  obtain ⟨rfl,rfl⟩ := clip_centered L w _ (List.mem_toFinset.mp j) n
  exact ⟨c,F,e.symm,h⟩

end Hex.Honey.World
