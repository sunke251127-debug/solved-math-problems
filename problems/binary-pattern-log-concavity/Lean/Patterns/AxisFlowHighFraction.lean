import Patterns.AxisFlowHighShift

/-!
# Single-step probabilities at high weight

The normalized mass between consecutive rows
lies between the same two translates as the
walk. A load-dependent factor bounds both ratios.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem HighRange.keeps (H : HighRange p n r s) (m : Model Z)
    (hi : i ≤ r) (hd : d ≤ p) :
    (1-2*loadFactor p n s)*tier m p n i 0 s ≤ tier m p n i d s := by
  have ha := H.place hi (by omega : 0+d ≤ p)
  simpa only [zero_add] using H.kept m ha hd le_rfl

theorem HighRange.walk_pos (H : HighRange p n r s) (m : Model Z) (hi : i ≤ r) :
    0 < walk m p n i 0 s := by
  have hw := (walk_limits m H.p_pos (H.room (by omega : i+1 ≤ r+2)) H.upper).1
  rw [zero_add] at hw
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr H.p_pos) (H.pos m hi le_rfl)) hw

theorem HighRange.cond_bounds (H : HighRange p n r s) (m : Model Z) (hi : i ≤ r) :
    0 < conditional m p n i s ∧ conditional m p n i s ≤ 1 := by
  have hh := H.row_pos m (high_origin p (Nat.succ_le_succ hi)) (Nat.le_succ s)
  refine ⟨div_pos (H.walk_pos m hi) hh,?_⟩
  rw [conditional,div_le_iff₀ hh,one_mul]
  cases i with
  | zero =>
    rw [expand_one]
    exact le_add_of_nonneg_right (mul_nonneg m.hb (H.pos m hi (Nat.zero_le _)).le)
  | succ i =>
    rw [expand_two,zero_add]
    exact le_add_of_nonneg_right (mul_nonneg m.hz (H.pos m (by omega) le_rfl).le)

theorem HighRow.ratio (H : HighRow m p n r s) (hi : i ≤ r) :
    (1-2*loadFactor p n s)*lead m i ≤ conditional m p n i s ∧
    (1-2*loadFactor p n s)*conditional m p n i s ≤ lead m i := by
  have ha := H.room (by omega : i+1 ≤ r+2)
  obtain ⟨hl,hu⟩ := ratio_band m H.width_eq H.p_pos ha H.upper
  obtain ⟨hf,hg⟩ := walk_limits m H.p_pos ha H.upper
  rw [zero_add] at hl hf
  rw [lead,H.width_eq,conditional]
  exact ratio_fractions (H.row_pos m (high_origin p (Nat.succ_le_succ hi)) (Nat.le_succ s))
    (mass_pos m (i+1)) (by linarith only [H.load.2])
    (H.keeps m hi le_rfl) hl hu hf hg (Nat.cast_nonneg _)

end Patterns.Weighted.AxisFlow
