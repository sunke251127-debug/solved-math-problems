import PoleTransport
import ForkTrace
import TwoTrineAxes

/-! A preserving reflection of a four-port positive centre would fix every ternary terminal by an external mark. Its port cannot be fixed by an internal mark. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem pole_stop (hk : 3≤k) (a : Optimal D.A k) (d : 0<(D.figures r).D)
    (m : p.g.mirror=true) (s : (!tint p.g.turn)=false)
    (q : (D.figures r).q=4) (b : t ∈ D.forks 3) : False := by
  have z := D.region_list hk a.2.2.1 a.2.2.2 r
  unfold Region.listed at z
  obtain ⟨L,y,c,F,e⟩ := D.matched_loose hk a q (by omega) (by decide) loose2 gridRun4
  have v := p.keeps_positive hk a d
  have w := p.area r
  rw [v] at w
  have h := place_clip_eq p.keep w
  rw [funext p.g.action] at h
  obtain ⟨i,j⟩ := fixed_marks y m s h e
  obtain ⟨x,l,u⟩ := D.trace_shadow trine_tables.rooms hk a d b e i
  have n := (D.at_joint.mp (D.root_near hk a d b)).1
  exact p.unpinned_four hk a d (Or.inl m) q b (p.shadow_fix v n u (j x l))

theorem two_exchange (hk : 3≤k) (a : Optimal D.A k) (d : 0<(D.figures r).D)
    (m : p.turns) (n : (D.forks 3).card=2) : (!tint p.g.turn)=true := by
  rcases p.double_order hk a d m n with z|⟨q,_⟩
  · exact z.2.2.2
  obtain ⟨t,b⟩ := card_pos.mp (show 0<(D.forks 3).card by omega)
  by_contra! w
  exact p.pole_stop hk a d (m.resolve_right w) (Bool.eq_false_iff.mpr w) q b

end Wheel

end Hex.Honey.World
