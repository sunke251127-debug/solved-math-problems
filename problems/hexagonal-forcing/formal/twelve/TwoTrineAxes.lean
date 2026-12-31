import OneTrineAxis

/-! With two ternary terminals every nonidentity involution exchanges them. The two central valencies occupy disjoint residue classes. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace Wheel
variable {D} (p : D.Wheel)

theorem double_order (hk : 3≤k) (a : Optimal D.A k) (d : 0<(D.figures r).D)
    (m : p.turns) (two : (D.forks 3).card=2) :
    ((D.figures r).q=2 ∧ 14≤k ∧ k%8=6 ∧ (!tint p.g.turn)=true) ∨
    ((D.figures r).q=4 ∧ 18≤k ∧ k%8=2) := by
  obtain ⟨b,j,_,_,_,_,_,_,u⟩ := D.double_profile trine_tables hk a d two.ge
  have e := p.even_hubs hk a d m
  rcases u with ⟨q,c,_⟩|⟨h,q,c,_⟩
  · refine .inl ⟨q,b,by omega,?_⟩
    by_contra! v
    have y := p.outside_even hk a (m.resolve_right v) (Bool.eq_false_iff.mpr v)
      (p.keeps_positive hk a d)
    rw [D.two_port_card hk a q true] at y
    omega
  exact .inr ⟨q,h,by omega⟩

theorem switches (hk : 3≤k) (a : Optimal D.A k) (d : 0<(D.figures r).D)
    (m : p.turns) (two : (D.forks 3).card=2) (b : t ∈ D.forks 3) :
    p.gateMap t≠t := by
  rcases p.double_order hk a d m two with v|v
  · exact p.free_terminals v.2.2.2 hk a t
  exact p.unpinned_four hk a d m v.1 b

end Wheel

end Hex.Honey.World
