import BareReflection
import ReflectLane
import Growth10
import KeepSource

/-! A reflection fixing a ten-port neutral region forces a five-five split, even if the local target is below five. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem mirror_ten (test : OnStock ReflectCore pool10) (hk : 3≤k) (a : Optimal D.A k)
    (q : (D.figures i).q=10) (d : (D.figures i).D=0)
    (v : p.areaMap i=i) (z : p.g.mirror=true) (b : Bool) :
    (D.ports b i).card=5 := by
  have l : Lower (OrderStates D.le) k := a.2.2.1 ▸ D.firm (witness_iff D.A)
  have h := D.separated (by omega) l
  have y := D.region_list hk a.2.2.1 a.2.2.2 i
  unfold Region.listed at y
  have g := D.optimal_compact hk a i
  have m : (D.sector i).core.card=10 := by
    have e : (D.sector i).core.card=(D.figures i).z := (D.sector i).bare_card g
    omega
  obtain ⟨B,u,c,F,j⟩ := Grow.sector _ level10 g d m
  have r : Congruent B.toFinset (D.bare i) := ⟨_,F,j⟩
  obtain ⟨L,x,m,f,p',t,o⟩ := test B u (r.symm.take_mirror (p.core_mirror g v z))
  have take {U} (place : (D.sector i).Assembly F U) (test : ReflectRow B U) :
      (D.ports b i).card=5 := by
    have e : Congruent (Seat.model B U).toFinset (D.clip i) :=
      ⟨_,F,(D.sector i).cells_of_model F g j place⟩
    have m : (Seat.part U).card=5 := by
      have r := e.symm.take_mirror (p.clip_mirror v z)
      have x : Hexagonal (D.clip i) := flat_iff_holeFree.mp ((D.sector i).truncated_flat g)
      refine test ?_ ?_ r
      · obtain ⟨_,G,y⟩ := e.symm
        rw [y]
        exact G.hex x
      obtain ⟨_,G,y⟩ := e.symm
      rw [y]
      exact G.perfect (D.clip_perfect g)
    have r := (D.port_model F h place).trans m
    have u := D.ports_count h i c
    cases b <;> cases c <;> simp at * <;> omega
  exact ((D.sector i).arranged F g d j q f).2.elim (fun w => take w p')
    (fun b => b.elim (fun w => take w t) (fun w => take w o))

end Wheel

end Hex.Honey.World
