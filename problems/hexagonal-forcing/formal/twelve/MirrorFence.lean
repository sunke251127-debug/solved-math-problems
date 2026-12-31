import OneMirror
import Wings

/-! In the binary case no cell outside an invariant region's clip may touch its own mirror image. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem fixed_private (hk : 3≤k) (a : Optimal D.A k) (z : p.g.mirror=true)
    (b : p.areaMap i=i) (d : D.Binary) (u : p.gateMap t=t) :
    D.room t.val ⊆ D.clip i := by
  obtain ⟨j,m,y,_⟩ := p.parent_area b u
  have v := p.one_region hk a z b y
  subst j
  have w := D.at_area.mpr m
  have size : (D.adjacentAreas t).card≤1 := by
    have c : ((D.adjacentAreas t).erase i).card≤1 := by
      rw [card_erase_of_mem w]
      have := d t
      omega
    have h : D.adjacentAreas t ⊆ {i} := by
      intro l r
      apply mem_singleton.mpr
      by_contra n
      have o := p.port (D.at_area.mp r)
      rw [u] at o
      have g : p.areaMap l≠i := fun e => n (p.area_action.injective (e.trans b.symm))
      have f : p.areaMap l=l := card_le_one.mp c _
        (mem_erase.mpr ⟨g,D.at_area.mpr o⟩) _ (mem_erase.mpr ⟨n,r⟩)
      exact n (p.one_region hk a z b f)
    exact (card_le_card h).trans (by simp)
  rw [D.area_card] at size
  have e : (D.sector i).sight t=D.room t.val := by
    apply eq_of_subset_of_card_le
    · exact fun _ r => (mem_filter.mp r).1
    rw [((D.sector i).sight_pair (D.optimal_compact hk a i) m).2,(D.trim_optimal hk a t).size]
    omega
  exact e ▸ D.sight_in_clip m

theorem fence (hk : 3≤k) (a : Optimal D.A k) (z : p.g.mirror=true)
    (b : p.areaMap i=i) (d : D.Binary) {x : Pt} (u : x ∈ D.A)
    (h : x=p.g.chart.f x ∨ Adj x (p.g.chart.f x)) : x ∈ D.clip i := by
  rcases D.cell_split u with ⟨j,m⟩|⟨t,m⟩
  · have n : p.g.chart.f x ∈ (p.areaMap j).val := by
      rw [p.area];exact mem_image_of_mem _ m
    have f : p.areaMap j=j := by
      rcases h with e|e
      · exact (regions D.rest).unique_cell n (e ▸ m)
      exact (regions D.rest).unique_adj n m e.symm
    exact mem_union_left _ (p.one_region hk a z b f ▸ m)
  have v : p.g.chart.f x ∈ D.room (p.gateMap t).val := by
    rw [p.room];exact mem_image_of_mem _ m
  have r : p.gateMap t=t := by
    obtain ⟨y,j,l⟩ := overlap_corner h
    exact Subtype.ext ((D.room_label v l).symm.trans (D.room_label m j))
  exact p.fixed_private hk a z b d r m

end Wheel

end Hex.Honey.World
