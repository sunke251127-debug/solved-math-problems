import MirrorBudget
import CentralZero
import MirrorRays
import RayNeighbour
import RayStops

/-! A six-terminal center cannot have a neighbour under both symmetries. A twelve-terminal center forces the residue 6 modulo 24. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace ThirdTurn
variable {D} (p : D.ThirdTurn)

theorem no_small_center (q : D.Mirror) (hk : 7≤k) (a : Optimal D.A k)
    (b : p.areaMap i=i) (r : q.areaMap i=i) (z : (D.figures i).q=6) : False := by
  have h : 3≤k := by omega
  obtain ⟨j,⟨n,t,m,w⟩,light⟩ := p.some_light q hk a b r
  have d : D.numRegion t=2 := by
    have y : 1 < (D.adjacentAreas t).card :=
      one_lt_card.mpr ⟨j,D.at_area.mpr w,i,D.at_area.mpr m,n⟩
    rw [← D.area_card]
    exact le_antisymm (D.binary_if_flat h a (p.no_defect h a) t) y
  obtain ⟨c,F,e,o⟩ := p.six_center h a b z
  obtain ⟨s,l,v⟩ := D.read_roster (D.optimal_compact h a i) e roster4 m
  obtain ⟨Z,u,f⟩ := D.ray_wing h a light n m w d v
  have apart : Apart (best3_3.toFinset \ (Seat.cap s).toFinset) (turned s Z).toFinset := by
    apply Apart.back F
    rw [image_sdiff _ _ F.inj,e,← v.2,← f]
    exact D.wing_far n w m
  obtain ⟨y,g,hit⟩ := all_obstructions s l Z u apart
  have member : F.f y ∈ D.wing i j t := by
    rw [f]
    exact mem_image_of_mem _ g
  exact p.wing_misses q h a b r w m n o member (hit.chart F)

theorem order_bound (p : D.ThirdTurn) (hk : 3≤k) (a : Optimal D.A k)
    (v : ParityMotion true D.A D.A) : k=3 ∨ k%24=6 := by
  obtain ⟨d,f⟩ := p.divisibility hk a
  by_cases l : 7≤k
  · obtain ⟨i,b⟩ := p.central_area hk a
    obtain ⟨g,m,e⟩ := v
    obtain ⟨q,_,r⟩ := p.reflection hk a b m e
    rcases p.center_size hk a b with t|t
    · exact (p.no_small_center q l a b r t.1).elim
    exact .inr (q.large_center hk a r t.1 (p.no_defect hk a) f)
  omega

end ThirdTurn

end Hex.Honey.World
