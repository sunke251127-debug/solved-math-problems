import TwoTrineAxes

/-! The product of two fork swaps fixes the fork. Hence no optimum with even one ternary terminal can have a half-turn and a reflection at the same time. -/
namespace Hex.Honey.World
open Finset Grow
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {i j r h l : D.Area} {t u v : D.Gate} {k : ℕ}

namespace PairAxes
variable {D} (p : D.PairAxes)

theorem terminal_product (t : D.Gate) :
    p.half.gateMap (p.first.gateMap t)=p.second.gateMap t := by
  have e : D.room (p.half.gateMap (p.first.gateMap t)).val=
      D.room (p.second.gateMap t).val := by
    rw [p.half.room,p.first.room,p.second.room,image_image,p.product]
  obtain ⟨x,m⟩ := D.end_non (D.gate (p.second.gateMap t))
  have z : Honey.corner x 0 ∈ corners x := mem_image_of_mem _ (mem_univ _)
  exact Subtype.ext ((D.room_label (t:=p.half.gateMap (p.first.gateMap t))
    (e.symm ▸ m) z).symm.trans (D.room_label m z))

include p in
theorem no_forks (hk : 3≤k) (a : Optimal D.A k) : D.forks 3=∅ := by
  by_contra n
  obtain ⟨t,b⟩ := nonempty_iff_ne_empty.mpr n
  obtain ⟨r,d,_⟩ := D.ternary_root hk a b
  have c := p.half.even_triples hk a p.rotate.switch
  have y := (D.fork_bound trine_tables hk a d).1
  have x := card_pos.mpr ⟨t,b⟩
  have two : (D.forks 3).card=2 := by omega
  have one : ((D.forks 3).erase t).card≤1 := by rw [card_erase_of_mem b,two]
  have z : p.first.gateMap t=p.half.gateMap t :=
    card_le_one.mp one _
      (mem_erase.mpr ⟨p.first.free_terminals p.colour hk a t,p.first.keeps_triple b⟩) _
      (mem_erase.mpr ⟨p.half.free_terminals p.rotate.switch hk a t,p.half.keeps_triple b⟩)
  apply p.second.switches hk a d (.inl p.even) two b
  rw [← p.terminal_product,z,p.half.gate_action t]

end PairAxes

end Hex.Honey.World
