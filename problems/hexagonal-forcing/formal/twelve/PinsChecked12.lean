import QuickBoard12

/-! Use an explicit equality between each panel and its rotated branch. All reductions here are checked by the Lean kernel. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Grow
namespace Saddle
variable {A B X Y U V S T R K : Finset Pt} {p q : Pt} {g h : Pose}

variable {D E J : List Pt} {s t u v : Seat} {L M N O : List Panel}
  {x y z r : Panel} {b : Bool} {k n : ℕ} {Z : Stock}


theorem pin_panel {X : List Pt} (x : Panel) (w : BranchCredit basePair.toFinset X.toFinset true k)
    (e : x.cells=turned s X) (h : DeepPins s k L) : DeepPins s k (x::L) := by
  intro y i
  rcases List.mem_cons.mp i with rfl|i
  · rw [e]
    exact w.turn s
  exact h _ i

structure RatedBlock (D : List Pt) (s : Seat) (L : List Panel) : Prop where
  board : DeepBoard D s 5 44 L
  masks : HalosOnly L

theorem RatedBlock.from_rows (w : DeepPins s 5 L) (h : allPanels D s 44 L=true) :
    RatedBlock D s L := ⟨(allPanels_right h w).1,(allPanels_right h w).2⟩

theorem RatedBlock.add (u : RatedBlock D s L) (v : RatedBlock D s M) :
    RatedBlock D s (L++M) := ⟨u.board.append v.board,u.masks.add v.masks⟩

theorem RatedBlock.accept (u : RatedBlock D s L) (v : Accepts D s Z L) :
    OuterShelf D s Z L := ⟨u.board,v,u.masks⟩

theorem OuterShelf.none {D : List Pt} {s : Seat} (v : Accepts D s Z []) :
    OuterShelf D s Z [] :=
  ⟨⟨by simp,by simp⟩,v,by simp [HalosOnly]⟩

theorem for_left (h : ∀ x ∈ L, x.marks=paint x.cells ∧
    ∀ p ∈ x.cells, -16≤p.1 ∧ p.1<32 ∧ -24≤p.2) : MarksOnly L := h

end Saddle
end Grow
end Hex.Honey
