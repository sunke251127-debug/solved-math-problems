import ProofBody12
import TightMask
import KeySplit

/-! The two types of right-hand arms are ranked together, so equality across the two path families is ruled out on the arms themselves. -/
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

variable {W F C G H : Finset Pt} {a e : Seat × Seat} {P : List Pose}
  {I J' : List (Seat × Seat)} {V₁ V₂ : Stock}


structure OuterShelf (D : List Pt) (s : Seat) (V₁ : Stock) (L : List Panel) : Prop where
  board : DeepBoard D s 5 44 L
  screen : Accepts D s V₁ L
  masks : HalosOnly L

theorem OuterShelf.merge (a : OuterShelf D s V₁ L) (b : OuterShelf D s V₂ M) :
    OuterShelf D s (V₁++V₂) (L++M) :=
  ⟨a.board.append b.board,a.screen.merge b.screen,a.masks.add b.masks⟩

theorem line_common (j : y ∈ M) (k : z ∈ N)
    (m : DeepBoard D t 5 44 M) (n : DeepBoard D t 5 44 N)
    (e : y.cells.toFinset=z.cells.toFinset) : line y=line z := by
  have r := congrArg (fun U : Finset Pt => ∑ p ∈ U, value p) e
  dsimp only at r
  rw [List.sum_toFinset _ (m.basic _ j).2.1,List.sum_toFinset _ (n.basic _ k).2.1] at r
  exact r

structure DoubleShelf (D : List Pt) (s : Seat) (V₁ V₂ : Stock) (M N : List Panel) : Prop where
  six : OuterShelf D s V₁ M
  eight : OuterShelf D s V₂ N
  keys : ((M++N).map line).Nodup

theorem DoubleShelf.unique (u : DoubleShelf D s V₁ V₂ M N) :
    (M.map line).Nodup ∧ (N.map line).Nodup ∧
    ∀ y ∈ M, ∀ z ∈ N, line y≠line z := by
  have a := u.keys
  rw [List.map_append] at a
  obtain ⟨b,c,d⟩ := List.pairwise_append.mp a
  exact ⟨b,c,fun y i z j => d _ (List.mem_map_of_mem i) _ (List.mem_map_of_mem j)⟩

def listArm {α : Type} (X Y : List α) (b : Bool) := if b then Y else X

theorem DoubleShelf.read (u : DoubleShelf D s V₁ V₂ M N) (b : Bool) :
    OuterShelf D s (listArm V₁ V₂ b) (listArm M N b) ∧
    ((listArm M N b).map line).Nodup := by
  cases b
  · exact ⟨u.six,u.unique.1⟩
  exact ⟨u.eight,u.unique.2.1⟩

end Saddle
end Grow
end Hex.Honey
