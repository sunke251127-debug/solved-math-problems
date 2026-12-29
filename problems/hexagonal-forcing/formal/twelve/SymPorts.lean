import SymRoot

/-! At an exceptional root, both the ordinary hubs and the shared terminals must occur in pairs. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k n : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem trunk (m : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (s : p.g.mirror=true ∨ (!tint p.g.turn)=true) :
    2 ∣ (D.hubSet r).card ∧ 2 ∣ (D.joint r).card := by
  have f := p.fixed_root m a g
  have ne (i : D.Area) (h : i≠r) : p.areaMap i≠r :=
    fun e => h (p.area_action.injective (e.trans f.symm))
  have R := (D.one_root m a g).1
  constructor
  · refine paired_card p.area_action ?_ (fun _ h => p.outside_root m a g s (D.in_hubSet.mp h).1)
    intro i z
    obtain ⟨v,t⟩ := D.in_hubSet.mp z
    refine D.in_hubSet.mpr ⟨ne _ v,?_⟩
    by_contra b
    have x := (R.six (ne _ v) b).1
    rw [p.port_size] at x
    have := (D.atHub.mp t).1
    omega
  have move (i : D.Area) (t : D.Gate) (x : t ∈ D.joint i) :
      p.gateMap t ∈ D.joint (p.areaMap i) := place_joint p.keep (p.area i) x
  refine paired_card p.gate_action (fun t x => f ▸ move r t x) ?_
  intro t x fix
  obtain ⟨v,b⟩ := D.other_joint x
  have u := move _ _ b
  rw [fix] at u
  exact p.outside_root m a g s v (D.other_unique R.binary x u (ne _ v)).symm

end Wheel

theorem even_ports (m : 0<n) (a : Optimal D.A (4*n+4)) (g : D.gap r=1)
    (x : ¬Asymmetric D.A) :
    2 ∣ (D.joint r).card ∧
    (((D.figures r).q=6 ∧ n%2=1) ∨ (((D.figures r).q=4 ∨ (D.figures r).q=8) ∧ n%2=0)) := by
  obtain ⟨p,s⟩ := D.wheel_of_motion a x
  obtain ⟨h,d⟩ := p.trunk m a g s
  unfold hubSet at h
  have w := (D.root_profile m a g).1
  rw [← D.downstream_card] at w
  have u := D.root_degrees m a g
  dsimp only at u
  exact ⟨d,by omega⟩

end Hex.Honey.World
