import GroveLines

/-! The five outward contacts at a ten-cell region have integral child sizes. Their sum plus one is its subtree size. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Forests
open World Grow Books.Sections Shores
open Shores.Five Shores.Delta
variable {D E : World} {i r : D.Area} {t s u v : D.Gate} {k n x y z a b c : ℕ}
  {T Z M W : Multiset ℕ}
theorem zero_scale (m : ℕ) (e : (8*m)%35=0) : times (m/35)=m := by
  have f : 8*m=35*(8*m/35) := by omega
  have z : 8*m/35=8*(m/35) := by omega
  unfold times
  omega

theorem Core.tall (p : Core D r k) (e : i≠r) (w : i ∉ D.hubs)
    (q : (D.split.neighbors i).card=6) (o : D.massAt i=22) :
    ∃ C : Multiset ℕ, C.card=5 ∧ unitWidth (node C)<D.A.card ∧ line D i=tallRow D.A.card C := by
  obtain ⟨t,m,l,u⟩ := p.inward e
  have b := p.both m l
  have a : D.breadth t i≠0 := by
    intro h
    have := (D.breadth_range p.lo p.opt (D.at_area.mpr m)).2.mp h
    have := (D.at_joint.mp b).2
    omega
  let V := (D.split.neighbors i).erase t
  let f (s : D.Gate) := D.breadth s i/35
  let C := V.val.map f
  have eq (s) (v : s ∈ V) : times (f s)=D.breadth s i := by
    unfold f
    apply zero_scale
    by_cases k : D.breadth s i=0
    · simp [k]
    have y := p.charge_out e (mem_erase.mp v).2 (u _ v) k
    rw [if_neg w] at y
    omega
  have sum : (∑ s ∈ V, D.breadth s i)=35*C.sum := by
    change (∑ s ∈ V, D.breadth s i)=35*(∑ s ∈ V, f s)
    rw [mul_sum]
    exact sum_congr rfl fun s v => (eq _ v).symm
  have total := D.breadth_row p.lo p.opt m
  rw [← add_sum_erase _ _ m,o,sum] at total
  have c : unitWidth (node C)=22+35*C.sum := by unfold unitWidth node;omega
  have E : portsAt D i V=C.map times := by
    rw [portsAt]
    unfold C
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun s g => (eq _ g).symm)
  refine ⟨C,?_,by omega,?_⟩
  · rw [show C=V.val.map f from rfl,Multiset.card_map]
    exact (card_erase_of_mem m).trans (by omega)
  change portsAt D i (D.split.neighbors i)=_
  rw [ports_take m,E,tallRow,show D.breadth t i=D.A.card-unitWidth (node C) by omega]

end Forests
end Hex.Honey
