import ThirdPlace
import TernaryGate

/-! A fixed area has three times an integer number of terminals.
The unique positive-defect area, if present, could not meet that test. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace ThirdTurn
variable {D} (p : D.ThirdTurn)

theorem fixed_ports (hk : 3≤k) (a : Optimal D.A k) (b : p.areaMap i=i) :
    3 ∣ (D.figures i).q := by
  change 3 ∣ (D.split.neighbors i).card
  refine p.gate_action.card_three ?_ (fun t m z => p.no_edge hk a m b z)
  intro t m
  exact b ▸ p.port m

theorem no_defect (p : D.ThirdTurn) (hk : 3≤k) (a : Optimal D.A k) (i : D.Area) :
    (D.figures i).D=0 := by
  by_contra z
  have l := D.region_list hk a.2.2.1 a.2.2.2 i
  have r := D.region_list hk a.2.2.1 a.2.2.2 (p.areaMap i)
  have h := p.clip_size i
  rw [(D.clip_card (D.optimal_compact hk a _)).2,(D.clip_card (D.optimal_compact hk a _)).2] at h
  have g := p.port_size i
  unfold Region.listed at l r
  have d : 0<(D.figures (p.areaMap i)).D := by omega
  have u := D.positive_unique hk a (Nat.pos_of_ne_zero z) d
  have := p.fixed_ports hk a u
  omega

theorem no_triples (p : D.ThirdTurn) (hk : 3≤k) (a : Optimal D.A k) :
    D.forks 3=∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,m⟩
  obtain ⟨r,q,_⟩ := D.ternary_root hk a m
  rw [p.no_defect hk a r] at q
  contradiction

theorem free_terminals (hk : 3≤k) (a : Optimal D.A k) (t : D.Gate) :
    p.gateMap t≠t := by
  intro fix
  have st : ∀ i ∈ D.adjacentAreas t, p.areaMap i ∈ D.adjacentAreas t := by
    intro i m
    exact D.at_area.mpr (fix ▸ p.port (D.at_area.mp m))
  have w := p.area_action.card_three st
    (fun i m e => p.no_edge hk a (D.at_area.mp m) e fix)
  rw [D.area_card] at w
  haveI := D.area_non (k:=k) (by omega) (a.2.2.1 ▸ D.firm (witness_iff D.A))
  have := D.area_pos t
  have := (D.six_cells hk a.2.2.1 a.2.2.2 t).1
  have m := (D.at_fork 3).mpr (show D.numRegion t=3 by omega)
  rw [p.no_triples hk a] at m
  contradiction

end ThirdTurn

end Hex.Honey.World
