import ForkWhole
import ForkFlags

/-! All three spokes are placed in one chart. The two single leaves may be interchanged, while the longer side has a distinguished position. -/
namespace Hex.Honey
open Finset Frontier Grow Charge
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {k m n : ℕ} {D : World} {i j r : D.Area} {t u w : D.Gate} {c : Bool}
variable {R : Matrix m} {L : List Tag} {P : List (Fin m × Bool)}


namespace Grow

abbrev Trio := Seat × Seat × Seat

def TriJoin (Z : Stock) (A : List Pt) (b : Trio) :=
  ∀ W ∈ addW, Apart (A.toFinset \ (Seat.cap b.1).toFinset) (turned b.1 W).toFinset →
  ∀ X ∈ add6, Apart (A.toFinset \ (Seat.cap b.2.1).toFinset) (turned b.2.1 X).toFinset →
  ∀ Y ∈ add6, Apart (A.toFinset \ (Seat.cap b.2.2).toFinset) (turned b.2.2 Y).toFinset →
  Apart (turned b.1 W).toFinset (turned b.2.1 X).toFinset →
  Apart (turned b.1 W).toFinset (turned b.2.2 Y).toFinset →
  Apart (turned b.2.1 X).toFinset (turned b.2.2 Y).toFinset →
  Within Z (A.toFinset ∪ (turned b.1 W).toFinset ∪
    (turned b.2.1 X).toFinset ∪ (turned b.2.2 Y).toFinset)

def TriRoute (A : List Pt) (s t u : Seat) (B : List Trio) (G : List Pose) :=
  ∃ v ∈ B, ∃ g ∈ G, aligned A A g=true ∧ markFit v.1 s g=true ∧
    ((markFit v.2.1 t g=true ∧ markFit v.2.2 u g=true) ∨
      (markFit v.2.1 u g=true ∧ markFit v.2.2 t g=true))

def TriScreen (A : List Pt) (L : List Tag) (P : List (Fin m × Bool))
    (pick : Fin m → Seat) (B : List Trio) (G : List Pose) :=
  ∀ z ∈ P, ∀ x ∈ P, ∀ y ∈ P,
  ¬FreeTriple 2 L z x y ∨ TriRoute A (pick z.1) (pick x.1) (pick y.1) B G

def UsableTrio (A : List Pt) (Z : Stock) (s t u : Seat) :=
  ∃ v : Trio, ∃ g : Pose, TriJoin Z A v ∧ aligned A A g=true ∧ markFit v.1 s g=true ∧
    ((markFit v.2.1 t g=true ∧ markFit v.2.2 u g=true) ∨
      (markFit v.2.1 u g=true ∧ markFit v.2.2 t g=true))

theorem TriJoin.long_blocked {A : List Pt} {v : Trio} {Z : Stock} (z : Accepts A v.1 addW []) :
    TriJoin Z A v := by
  intro W w a
  obtain ⟨_,i,_⟩ := z W w a
  contradiction

theorem TriJoin.first_blocked {A : List Pt} {v : Trio} {Z : Stock}
    (z : Accepts A v.2.1 add6 []) : TriJoin Z A v := by
  intro _ _ _ X x a
  obtain ⟨_,i,_⟩ := z X x a
  contradiction

theorem TriJoin.last_blocked {A : List Pt} {v : Trio} {Z : Stock}
    (z : Accepts A v.2.2 add6 []) : TriJoin Z A v := by
  intro _ _ _ _ _ _ Y y a
  obtain ⟨_,i,_⟩ := z Y y a
  contradiction

end Grow

end Hex.Honey
