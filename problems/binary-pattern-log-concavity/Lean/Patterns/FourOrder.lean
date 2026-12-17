import Patterns.LengthOrder
import Patterns.FourRecurrence

/-! The two-step transfer preserves three likelihood-ratio comparisons.
They are checked at the third row for each boundary. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open Length

def shift (a : Coeffs) : Coeffs
  | 0 => 0
  | i+1 => a i

def blend (z : ℝ) (a b : Coeffs) : Coeffs := fun i => z*a i+b i

def aux (z : ℝ) (p q : Coeffs) := shift (blend z p q)

def advance (z : ℝ) (p q : Coeffs) := shift (q+aux z p q)

structure Active (a : Coeffs) : Prop where
  nn : ∀ i, 0 ≤ a i
  hit : ∃ i, 0 < a i

variable {a b c : Coeffs} {z : ℝ}

theorem Active.shifted (h : Active a) : Active (shift a) := by
  obtain ⟨i,hi⟩ := h.hit
  refine ⟨?_,i+1,hi⟩
  rintro (_|j)
  · exact le_rfl
  · exact h.nn _

theorem Active.plus (h : Active a) (g : Active b) : Active (a+b) := by
  obtain ⟨i,hi⟩ := h.hit
  exact ⟨fun j => add_nonneg (h.nn j) (g.nn j),i,add_pos_of_pos_of_nonneg hi (g.nn i)⟩

theorem Active.blended (h : Active a) (g : Active b) (hz : 0 ≤ z) : Active (blend z a b) := by
  have he i := mul_nonneg hz (h.nn i)
  obtain ⟨i,hi⟩ := g.hit
  exact ⟨fun j => add_nonneg (he j) (g.nn j),i,add_pos_of_nonneg_of_pos (he i) hi⟩

theorem chain (ha : Active a) (hb : Active b) (hc : Active c)
    (hab : Precedes a b) (hbc : Precedes b c) : Precedes a c := by
  intro i j hij
  by_cases hj : 0 < b j
  · apply le_of_mul_le_mul_left _ hj
    linarith only [mul_le_mul_of_nonneg_left (hbc i j hij) (ha.nn j),
      mul_le_mul_of_nonneg_left (hab i j hij) (hc.nn j)]
  have he := le_antisymm (le_of_not_gt hj) (hb.nn j)
  by_cases hi : 0 < b i
  · have hh := hab i j hij
    rw [he,mul_zero] at hh
    exact (mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left hh hi)
      (hc.nn i)).trans (mul_nonneg (ha.nn i) (hc.nn j))
  have he' := le_antisymm (le_of_not_gt hi) (hb.nn i)
  obtain ⟨k,hk⟩ := hb.hit
  rcases le_or_gt k j with h|h
  · have hh := hab k j h
    rw [he,mul_zero] at hh
    exact (mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left hh hk)
      (hc.nn i)).trans (mul_nonneg (ha.nn i) (hc.nn j))
  · have hh := hbc i k (by omega)
    rw [he',zero_mul] at hh
    exact (mul_nonpos_of_nonneg_of_nonpos (ha.nn j) (nonpos_of_mul_nonpos_right hh hk)).trans
      (mul_nonneg (ha.nn i) (hc.nn j))

theorem shifts (h : Precedes a b) : Precedes (shift a) (shift b) := by
  rintro (_|i) (_|j) hij <;> simp [shift]
  exact h i j (by omega)

theorem earlier (ha : Precedes a c) (hb : Precedes b c) : Precedes (a+b) c := by
  intro i j hij
  simp only [Pi.add_apply,add_mul]
  exact add_le_add (ha i j hij) (hb i j hij)

theorem later (ha : Precedes c a) (hb : Precedes c b) : Precedes c (a+b) := by
  intro i j hij
  simp only [Pi.add_apply,mul_add]
  exact add_le_add (ha i j hij) (hb i j hij)

theorem refl (a : Coeffs) : Precedes a a := by intro i j _; exact le_of_eq (mul_comm _ _)

structure Coupled (z : ℝ) (p q : Coeffs) : Prop where
  before : Precedes p q
  middle : Precedes q (aux z p q)
  after : Precedes (shift p) (blend z q (shift q))

end Patterns.Four
