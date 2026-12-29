import TrineParity

/-! With a single ternary terminal, a nonidentity involution must be a preserving mirror. The central region has two ports and the order is 1 modulo 8. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem unpinned_four (hk : 3≤k) (a : Optimal D.A k)
    (d : 0<(D.figures r).D) (m : p.turns) (q : (D.figures r).q=4)
    (b : t ∈ D.forks 3) : p.gateMap t≠t := by
  intro f
  have c : (!tint p.g.turn)=false :=
    Bool.eq_false_iff.mpr (fun w => p.free_terminals w hk a t f)
  have y : p.g.mirror=true := m.resolve_right (by rw [c];decide)
  have e := p.defect_two hk a d m
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have u := D.matched_loose hk a q (by omega) (by decide) loose2 gridRun4
  exact no_pin_four u (p.pin_of_port hk a y c (p.keeps_positive hk a d) f
    (D.at_joint.mp (D.root_near hk a d b)).1)

theorem single_order (hk : 3≤k) (a : Optimal D.A k) (d : 0<(D.figures r).D)
    (m : p.turns) (one : (D.forks 3).card=1) :
    p.g.mirror=true ∧ (!tint p.g.turn)=false ∧ (D.figures r).q=2 ∧
      9≤k ∧ k%8=1 ∧ D.losses=∅ := by
  obtain ⟨t,b⟩ := card_pos.mp (show 0<(D.forks 3).card by omega)
  have f : p.gateMap t=t := card_le_one.mp one.le _ (p.keeps_triple b) _ b
  have c : (!tint p.g.turn)=false :=
    Bool.eq_false_iff.mpr (fun z => p.free_terminals z hk a t f)
  have y : p.g.mirror=true := m.resolve_right (by rw [c];decide)
  have e := p.defect_two hk a d m
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  have q : (D.figures r).q=2 := by
    have n : (D.figures r).q≠4 := fun s => p.unpinned_four hk a d m s b f
    omega
  have x := p.outside_even hk a y c (p.keeps_positive hk a d)
  rw [D.two_port_card hk a q true] at x
  have l := D.fork_min hk a ⟨t,b⟩
  obtain ⟨h,_,j,_,_,_,_,s⟩ :=
    D.residue_one_profile trine_tables hk a d (by omega) b
  have u := p.even_hubs hk a d m
  exact ⟨y,c,q,h,by omega,j⟩

end Wheel

end Hex.Honey.World
