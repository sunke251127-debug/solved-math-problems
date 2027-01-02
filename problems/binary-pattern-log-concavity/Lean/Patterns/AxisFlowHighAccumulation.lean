import Patterns.AxisFlowHighError

/-!
# A linear bound for the accumulated error

The conditional probability controls both
the contraction and the single-step cost. Only
the small Pascal defect accumulates linearly.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

theorem high_accumulate (hw : 0 ≤ W) (ht : 0 ≤ t) (hx : 0 ≤ X)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (ha : |A| ≤ (6+X/10000000)*W*t)
    (hb : |B+(1-q)*A| ≤ (3*q+1/10000000)*W*t) :
    |B| ≤ (6+(X+1)/10000000)*W*t := by
  have hp := sub_nonneg.mpr hu
  have hh := mul_nonneg hq (mul_nonneg hw ht)
  have hv := mul_nonneg hx hh
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hb).1,mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hp,hh,hv]
  linarith only [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hp,hh,hv]

theorem HighRow.accumulate (H : HighRow m p n r s) (hi : i ≤ r) :
    |meanError m p n i s| ≤ (6+(i:ℝ)/10000000)*p*loadFactor p n s := by
  induction i with
  | zero => simpa only [Nat.cast_zero,zero_div,add_zero] using H.error_start
  | succ i ih =>
    rw [Nat.cast_succ]
    obtain ⟨hq,hu⟩ := H.cond_bounds m hi
    exact high_accumulate (Nat.cast_nonneg p) H.load.1.le (Nat.cast_nonneg i)
      hq.le hu (ih (by omega)) (H.error_step hi)

theorem HighRow.last_fraction (H : HighRow m p n (i+1) s) :
    ((i:ℝ)+1)*conditional m p n (i+1) s ≤ 100000 := by
  have ha := high_origin p (le_refl (i+2))
  have he := H.rare ha (by have := H.odd; omega) le_rfl
  rw [Nat.cast_succ] at he
  rw [conditional,← mul_div_assoc,div_le_iff₀ (H.row_pos m ha (Nat.le_succ _))]
  exact he

end Patterns.Weighted.AxisFlow
