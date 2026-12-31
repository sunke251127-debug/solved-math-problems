import HallSide

/-! Closure on edges lifts to the matching order. A nonempty tight set always contains a terminal block. -/
namespace Hex.Honey.World
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable (D : World) {b : D.Block} {t u : D.Gate} {k : ℕ}
variable {U : Finset V} {e : Seg} {c : Bool} {v z : V} {X Y A : Finset Pt}

theorem follow_shut (h : Tight D.A U true) (r : D.R v z) : v ∈ U → z ∈ U := by
  induction r with
  | refl => exact id
  | @tail a b _ p ih =>
    intro t
    obtain ⟨e,x,⟨rfl,rfl⟩|⟨y,rfl,rfl⟩⟩ := p
    · exact h.shut _ x (ih t)
    exact (D.through_pair h y).mpr (ih t)

theorem precede_shut (h : Tight D.A U false) (r : D.R v z) : z ∈ U → v ∈ U := by
  induction r with
  | refl => exact id
  | @tail a b _ p ih =>
    intro t
    obtain ⟨e,x,⟨rfl,rfl⟩|⟨y,rfl,rfl⟩⟩ := p
    · exact ih (h.shut _ x t)
    exact ih ((D.through_pair h y).mp t)

theorem has_end (h : Tight D.A U c) : ∃ t : D.Gate, t.val.val ⊆ U := by
  obtain ⟨v,m⟩ := h.present
  cases c
  · obtain ⟨b,s,p⟩ := D.law.ancestor (D.lab v)
    have k : D.Ends b := Or.inl (mem_minima.mp s)
    refine ⟨⟨b,D.inTops.mpr k⟩,fun x y => D.precede_shut h ?_ m⟩
    apply (D.by_lab (D.block_sub b y) (h.sub m)).mp
    rw [(D.labelled.mp y).2]
    exact p
  obtain ⟨b,s,p⟩ := D.law.dual.ancestor (D.lab v)
  have k : D.Ends b := Or.inr (mem_minima.mp s)
  refine ⟨⟨b,D.inTops.mpr k⟩,fun x y => D.follow_shut h ?_ m⟩
  apply (D.by_lab (h.sub m) (D.block_sub b y)).mp
  rw [(D.labelled.mp y).2]
  exact p

end Hex.Honey.World
