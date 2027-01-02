import Patterns.AxisFlowRatioMass

/-!
# How conditioning changes the single-step fraction

Both directions use the same retained fraction.
The loss of mass to an additional offset therefore
affects the current single-step share only once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem ratio_fractions {A B C D E F L : ℝ}
    (hB : 0 < B) (hD : 0 < D)
    (hL : 0 ≤ L) (h : L*C ≤ F)
    (hl : F*D ≤ B*E) (hu : B*E ≤ C*D)
    (ha : x*F ≤ A) (hb : A ≤ x*C) (hx : 0 ≤ x) :
    L*(x*E/D) ≤ A/B ∧ L*(A/B) ≤ x*E/D := by
  constructor
  · rw [← mul_div_assoc,div_le_div_iff₀ hD hB]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ L*x by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hx) hD.le,
      mul_le_mul_of_nonneg_right ha hD.le]
  rw [← mul_div_assoc,div_le_div_iff₀ hB hD]
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ L*D by positivity),
    mul_le_mul_of_nonneg_right h (show 0 ≤ x*D by positivity),
    mul_le_mul_of_nonneg_left hl hx]

theorem LongRange.ratio (h : LongRange p n r s) (m : Model Z) (hw : m.p=(p:ℝ))
    (hi : i ≤ r) :
    (1-4/3*loadFactor p n s)*lead m i ≤ conditional m p n i s ∧
    (1-4/3*loadFactor p n s)*conditional m p n i s ≤ lead m i := by
  have hp : 1 ≤ p := le_trans (by decide) h.hp
  have ha := h.room_all (by omega : i+1 ≤ r+2)
  obtain ⟨hl,hu⟩ := ratio_band m hw hp ha h.order_le
  obtain ⟨hf,hg⟩ := walk_limits m hp ha h.order_le
  rw [zero_add] at hl hf
  rw [lead,hw,conditional]
  exact ratio_fractions (h.room_pos m (by omega : i+1 ≤ r+1) (Nat.zero_le _) (by omega : s ≤ s+1))
    (mass_pos m (i+1)) (by linarith only [h.small])
    (h.keeps m hi le_rfl) hl hu hf hg (Nat.cast_nonneg _)

end Patterns.Weighted.AxisFlow
