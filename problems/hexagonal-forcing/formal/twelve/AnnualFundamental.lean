import AnnualLower

/-! The exact steps, with no upper bound imposed on the degree of a competing quasipolynomial. -/
namespace Hex.Honey
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shores.Annual
variable {p q n d m x y : ℕ} {f g : ℕ → ℤ}

set_option maxRecDepth 12000

theorem divide16 (i : ℕ) (d : i∣16) : i=16 ∨ i∣8 := by
  have v : ∀ j : Fin 17, j.val∣16 → j.val=16 ∨ j.val∣8 := by decide
  exact v ⟨i,by have := Nat.le_of_dvd (by decide : 0<16) d;omega⟩ d

theorem divide240 (i : ℕ) (d : i∣240) : i=240 ∨ i∣120 ∨ i∣80 ∨ i∣48 := by
  have v : ∀ j : Fin 241, j.val∣240 → j.val=240 ∨ j.val∣120 ∨ j.val∣80 ∨ j.val∣48 := by decide
  exact v ⟨i,by have := Nat.le_of_dvd (by decide : 0<240) d;omega⟩ d

theorem periods_grouped (p : ℕ) : Quasi p (total grouped) ↔ 16∣p := by
  constructor
  · intro e
    have c := totalP.common e (by decide)
    rcases divide16 _ (Nat.gcd_dvd_left 16 p) with t|t
    · have l := Nat.gcd_dvd_right 16 p
      rwa [t] at l
    exact (fails8 (c.multiple t)).elim
  exact fun h => ⟨5,totalP.multiple h⟩

theorem periods_reduced (p : ℕ) : Quasi p (total reduced) ↔ 240∣p := by
  constructor
  · intro e
    have c := totalR.common e (by decide)
    rcases divide240 _ (Nat.gcd_dvd_left 240 p) with t|t|t|t
    · have l := Nat.gcd_dvd_right 240 p
      rwa [t] at l
    · exact (fails120 (c.multiple t)).elim
    · exact (fails80 (c.multiple t)).elim
    exact (fails48 (c.multiple t)).elim
  exact fun h => ⟨5,totalR.multiple h⟩

end Shores.Annual
end Hex.Honey
