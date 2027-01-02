import ShorePath

/-! A simultaneous two-port placement for a four-port centre that keeps both unit weights. -/
namespace Hex.Honey.Books
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
open scoped Classical
open World
variable {A B : Finset Pt} {D E : World} {i j : D.Area} {t : D.Gate} {k : ℕ}

open Grow Charge Frontier
variable {S Z : Stock} {H : List Pt} {m : ℕ} {R : Matrix m} {L : List Tag}
  {P : List (Fin m × Bool)} {U : List (Seat × Seat)} {G : List Pose}
  {f : V → Fin m} {pick : Fin m → Seat}

theorem long_route (id : Identified H R f) (check : Pruned R 2 L P)
    (loc : ∀ w ∈ P, SeatsAt H f [w] [pick w.1]) (screen : PairDesk H true 2 0 L P pick U G)
    (use : ∀ p ∈ U, JoinsAt Z H p.1 p.2 addW addW) : LongRoute Z H := by
  intro E j t u a d s e
  obtain ⟨_,_,h⟩ := e
  exact E.pair_at (by decide) a d s (fun _ => rfl) id check loc screen use h

theorem LongRoute.mono (a : LongRoute S H) (m : ∀ C ∈ S, C ∈ Z) : LongRoute Z H := by
  intro E j t u q h v e
  obtain ⟨B,b,r⟩ := a E q h v e
  exact ⟨B,m B b,r⟩

end Hex.Honey.Books
