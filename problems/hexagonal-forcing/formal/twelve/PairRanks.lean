import AxisProduct
import OneMirror
import FourOrbit

/-! All regions outside the central one occur in orbits of length four. The region type is intrinsic. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem preserves_tag (hk : 3≤k) (a : Optimal D.A k) (j : D.Area) :
    D.tag (p.areaMap j)=D.tag j := by
  have y : (D.clip (p.areaMap j)).card=(D.clip j).card := by
    rw [place_clip_eq p.keep (p.area j),card_image_of_injective _ p.g.chart.inj]
  rw [(D.clip_card (D.optimal_compact hk a _)).2,(D.clip_card (D.optimal_compact hk a _)).2] at y
  have l := D.region_list hk a.2.2.1 a.2.2.2 j
  have r := D.region_list hk a.2.2.1 a.2.2.2 (p.areaMap j)
  have z := p.port_size j
  unfold Region.listed at l r
  unfold tag
  split_ifs <;> omega

end Wheel

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem count_four (hk : 3≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) (X : Finset D.Area) (m : i ∉ X)
    (u : ∀ j ∈ X, p.half.areaMap j ∈ X)
    (v : ∀ j ∈ X, p.first.areaMap j ∈ X) : 4 ∣ X.card := by
  refine orbit_card_four p.half.area_action p.first.area_action p.commute u v ?_ ?_ ?_
  · intro j n t
    exact m (p.half.unique p.rotate.switch hk a b t ▸ n)
  · intro j n t
    exact m (p.first.unique p.colour hk a c t ▸ n)
  intro j n t
  have e : p.second.areaMap i=i := by rw [← p.axes,Function.comp_apply,c,b]
  have h : p.second.areaMap j=j := by
    rw [← p.axes,Function.comp_apply,← t,p.half.area_action j]
  exact m (p.second.one_region hk a p.even e h ▸ n)

theorem tag_residue (hk : 3≤k) (a : Optimal D.A k) (b : p.half.areaMap i=i)
    (c : p.first.areaMap i=i) (u : ℕ) :
    D.qty u%4=if D.tag i=u then 1 else 0 := by
  let X := univ.filter (fun j => D.tag j=u)
  have hold (q : D.Wheel) (d : q.areaMap i=i) :
      ∀ j ∈ X.erase i, q.areaMap j ∈ X.erase i := by
    intro j m
    obtain ⟨n,h⟩ := mem_erase.mp m
    exact mem_erase.mpr ⟨fun e => n (q.area_action.injective (e.trans d.symm)),
      mem_filter.mpr ⟨mem_univ _,(q.preserves_tag hk a _).trans (mem_filter.mp h).2⟩⟩
  have x := p.count_four hk a b c (X.erase i) (notMem_erase _ _) (hold _ b) (hold _ c)
  rw [D.qty_card]
  change X.card%4=_
  by_cases h : D.tag i=u
  · have m : i ∈ X := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [if_pos h]
    rw [card_erase_of_mem m] at x
    have := card_pos.mpr ⟨i,m⟩
    omega
  have m : i ∉ X := fun q => h (mem_filter.mp q).2
  rw [erase_eq_of_notMem m] at x
  rw [if_neg h]
  omega

end PairAxes

end Hex.Honey.World
