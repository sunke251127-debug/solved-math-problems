import Patterns.FourTile

/-! Lift adjacent cross products to the entire interval. The second
row need only vanish below the start of the first one. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open Length

theorem adjacent {p q : Coeffs} {a b : ℕ} (hp : Active p) (hq : Active q)
    (off : ∀ i, i < a ∨ b < i → p i=0)
    (pos : ∀ i, a ≤ i → i ≤ b → 0 < p i)
    (low : ∀ i, i < a → q i=0)
    (step : ∀ i, a ≤ i → i < b → p (i+1)*q i ≤ p i*q (i+1)) : Precedes p q := by
  intro i j hij
  by_cases h : i < a
  · rw [low _ h,mul_zero]
    exact mul_nonneg (hp.nn _) (hq.nn _)
  by_cases h' : b < j
  · rw [off _ (.inr h'),zero_mul]
    exact mul_nonneg (hp.nn _) (hq.nn _)
  clear hq
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h₁ ih =>
    have hh := mul_le_mul_of_nonneg_right (step j (by omega) (by omega)) (hp.nn i)
    have hg := mul_le_mul_of_nonneg_right (ih (by omega)) (hp.nn (j+1))
    apply le_of_mul_le_mul_left _ (pos j (by omega) (by omega))
    linarith only [hh,hg]

namespace Law
variable (w : Law)

theorem compare_tile (j : ℕ) {q : Coeffs} (h : Active q)
    (hl : ∀ i, i < j-w.e.toNat → q i=0)
    (ht : ∀ i, j-w.e.toNat ≤ i → i < 2*j →
      w.tile j (i+1)*q i ≤ w.tile j i*q (i+1)) : Precedes (w.tile j) q :=
  adjacent (w.active j) h (fun _ => w.off) (fun _ => w.tile_pos) hl ht

theorem compare_shift (j : ℕ) {q : Coeffs} (h : Active q)
    (hl : ∀ i, i < j-w.e.toNat+1 → q i=0)
    (ht : ∀ i, j-w.e.toNat ≤ i → i < 2*j →
      w.tile j (i+1)*q (i+1) ≤ w.tile j i*q (i+2)) : Precedes (shift (w.tile j)) q := by
  apply adjacent (a := j-w.e.toNat+1) (b := 2*j+1) (w.active j).shifted h _ _ hl
  · rintro (_|i) hi hj
    · omega
    exact ht i (by omega) (by omega)
  · rintro (_|i) hi
    · rfl
    exact w.off (by omega)
  · rintro (_|i) hi hj
    · omega
    exact w.tile_pos (by omega) (by omega)

end Law

end Patterns.Four
