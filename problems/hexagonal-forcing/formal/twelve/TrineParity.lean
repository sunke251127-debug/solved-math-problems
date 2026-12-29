import FourTurns
import SizeAlphabet
import HalfForks
import ThirdOrder

/-! A half-turn or reflection fixes the unique region of positive defect. Both the remaining regions and the set of hubs have even cardinality. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem keeps_defect (hk : 3≤k) (a : Optimal D.A k) (j : D.Area) :
    (D.figures (p.areaMap j)).D=(D.figures j).D := by
  rw [← (Books.labels D hk a _).2.2,← (Books.labels D hk a j).2.2,
    p.area,card_image_of_injective _ p.g.chart.inj]

theorem keeps_positive (hk : 3≤k) (a : Optimal D.A k)
    (d : 0<(D.figures r).D) : p.areaMap r=r :=
  D.positive_unique hk a d (by rw [p.keeps_defect hk a];exact d)

def turns := p.g.mirror=true ∨ (!tint p.g.turn)=true

theorem unique_positive (hk : 3≤k) (a : Optimal D.A k)
    (d : 0<(D.figures r).D) (m : p.turns) (b : p.areaMap i=i) : i=r := by
  rcases m with m|m
  · exact p.one_region hk a m (p.keeps_positive hk a d) b
  exact p.unique m hk a (p.keeps_positive hk a d) b

theorem even_hubs (hk : 3≤k) (a : Optimal D.A k)
    (d : 0<(D.figures r).D) (m : p.turns) : 2 ∣ D.hubs.card := by
  apply paired_card p.area_action
  · intro i v
    rw [D.atHub,p.port_size,p.keeps_defect hk a]
    exact D.atHub.mp v
  intro i v f
  have b := (D.atHub.mp v).2
  rw [p.unique_positive hk a d m f] at b
  omega

theorem defect_two (hk : 3≤k) (a : Optimal D.A k)
    (d : 0<(D.figures r).D) (m : p.turns) : (D.figures r).D=2 := by
  have y : 2 ∣ (univ.erase r).card := by
    apply paired_card p.area_action
    · intro i v
      refine mem_erase.mpr ⟨fun e => (mem_erase.mp v).1 ?_,mem_univ _⟩
      exact p.area_action.injective (e.trans (p.keeps_positive hk a d).symm)
    intro i u f
    exact (mem_erase.mp u).1 (p.unique_positive hk a d m f)
  rw [card_erase_of_mem (mem_univ _),card_univ,D.trine_populations hk a d] at y
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  omega

theorem keeps_triple (m : t ∈ D.forks 3) : p.gateMap t ∈ D.forks 3 :=
  (D.at_fork 3).mpr ((p.arity_same _).trans ((D.at_fork 3).mp m))

end Wheel

end Hex.Honey.World
