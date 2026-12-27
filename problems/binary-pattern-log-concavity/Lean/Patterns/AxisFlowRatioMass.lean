import Patterns.AxisFlowWalkMass
import Patterns.AxisFlowBaseline

/-!
# Two exact bounds on consecutive mass ratios

Normalize each row by its zero-order mass. The
normalized next row lies between two translations
of its predecessor. On a double step the lower
and upper inequalities exchange roles.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem ratio_band {R : ℕ} (m : Model Z) (hw : m.p=(p:ℝ)) (hp : 1 ≤ p)
    (ha : Room p R n (i+1) a) (hs : s ≤ R) :
    tier m p n i (a+p) s*mass m (i+1) ≤ tier m p n (i+1) a s*mass m i ∧
    tier m p n (i+1) a s*mass m i ≤ tier m p n i a s*mass m (i+1) := by
  induction i generalizing a with
  | zero =>
    obtain ⟨hl,hu⟩ := walk_limits m hp ha hs
    have ht := tier_decreasing m hp (ha.step le_rfl) hs (show a ≤ a+p by omega)
    rw [expand_one,mass.eq_1,mass.eq_2,hw]
    constructor <;> linarith only [hl,hu,mul_le_mul_of_nonneg_left ht m.hb]
  | succ i ih =>
    have h₁ := (ih (ha.fewer (by omega : i+1 ≤ i+2))).1
    have h₂ := (ih (ha.step le_rfl)).2
    obtain ⟨hl,hu⟩ := walk_limits m hp ha hs
    rw [expand_two,mass.eq_3 m i,hw]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₂ m.hz,
        mul_le_mul_of_nonneg_right hl (mass_pos m (i+1)).le]
    linarith only [mul_le_mul_of_nonneg_left h₁ m.hz,
      mul_le_mul_of_nonneg_right hu (mass_pos m (i+1)).le]

def conditional (m : Model Z) (p n i s : ℕ) :=
  walk m p n i 0 s / tier m p n (i+1) 0 s

theorem LongRange.cond_mul (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    conditional m p n i s*tier m p n (i+1) 0 s = walk m p n i 0 s :=
  div_mul_cancel₀ _ (h.room_pos m (by omega : i+1 ≤ r+1) (Nat.zero_le _) (by omega : s ≤ s+1)).ne'

theorem LongRange.cond_bounds (h : LongRange p n r s) (m : Model Z) (hi : i ≤ r) :
    0 < conditional m p n i s ∧ conditional m p n i s ≤ 1 := by
  have hh := h.room_pos m (by omega : i+1 ≤ r+1) (Nat.zero_le _) (by omega : s ≤ s+1)
  refine ⟨div_pos (h.walk_pos m hi) hh,?_⟩
  rw [conditional,div_le_iff₀ hh,one_mul]
  cases i with
  | zero =>
    rw [expand_one]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (h.room_pos m (by omega) (by omega) (by omega)).le)
  | succ i =>
    rw [expand_two]
    exact le_add_of_nonneg_right (mul_nonneg m.hz (h.room_pos m (by omega) (by omega) (by omega)).le)

end Patterns.Weighted.AxisFlow
