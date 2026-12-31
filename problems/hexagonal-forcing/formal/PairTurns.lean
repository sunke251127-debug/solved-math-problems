import TintSeats
import Middle3x0
import Middle4x0
import Middle4x2

/-! Ordered pairs of differently coloured seats on the three
possible centers. A pair can be reversed by reversing the two lists. -/
namespace Hex.Honey.Grow
open Finset
set_option autoImplicit false
variable {A : List Pt} {L : List Seat} {s t : Seat} {P Q Z Y : Stock}
variable {B : List (Seat × Seat)} {G : List Pose}

theorem JoinsAt.reversed (u : JoinsAt Z A s t P Q) : JoinsAt Z A t s Q P := by
  intro X x l Y y r b
  rw [union_right_comm]
  exact u _ y r _ x l b.symm

def PairTurns (A : List Pt) (L : List Seat) (B : List (Seat × Seat)) (G : List Pose) :=
  ∀ s ∈ L, ∀ t ∈ L, tint s.2 ≠ tint t.2 →
  ∃ q ∈ B, ∃ g ∈ G, markFit q.1 s g=true ∧ markFit q.2 t g=true ∧ aligned A A g=true

def FitsCenter (A : List Pt) (L : List Seat) (P Q Z : Stock) :=
  ∀ s ∈ L, ∀ t ∈ L, tint s.2 ≠ tint t.2 →
  ∃ u v g, markFit u s g=true ∧ markFit v t g=true ∧ aligned A A g=true ∧
    JoinsAt Z A u v P Q

theorem PairTurns.use (h : PairTurns A L B G)
    (f : ∀ q ∈ B, JoinsAt Z A q.1 q.2 P Q) : FitsCenter A L P Q Z := by
  intro s a t b n
  obtain ⟨q,m,g,_,x,y,r⟩ := h _ a _ b n
  exact ⟨_,_,_,x,y,r,f q m⟩

theorem FitsCenter.mono (h : FitsCenter A L P Q Z) (m : ∀ i ∈ Z, i ∈ Y) :
    FitsCenter A L P Q Y := by
  intro s a t b n
  obtain ⟨u,v,g,x,y,r,z⟩ := h _ a _ b n
  exact ⟨u,v,g,x,y,r,z.mono m⟩

end Hex.Honey.Grow
