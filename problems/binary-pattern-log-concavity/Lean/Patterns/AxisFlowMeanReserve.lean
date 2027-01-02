import Patterns.AxisFlowLongRange

/-!
# Length-dependent lower bound on a translated mean

All shifts needed for the two mean increments lie
in the same three-quarter reserve. Applying this to
a first Pascal difference also controls row mass.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p n r s i j a b d : ℕ} {t u v w x y z : ℝ}

theorem LongRange.base (h : LongRange p n r s) (hi : i ≤ r) (ha : a ≤ p) :
    a+i*p ≤ (r+1)*p := by
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_right p hi
  omega

theorem LongRange.room_pos (h : LongRange p n r s) (m : Model Z)
    (hi : i ≤ r+1) (ha : a ≤ p) (hj : j ≤ s+1) : 0 < tier m p n i a j := by
  have hs := h.order_le
  exact tier_pos m (le_trans (by decide) h.hp) (h.room hi ha) (by omega)

theorem LongRange.three (h : LongRange p n r s) :
    3/4*(n:ℝ) ≤ n-((r+1:ℕ):ℝ)*p-s := by
  have hh : 4*(((r+1:ℕ):ℝ)*p+s) ≤ n := by exact_mod_cast h.leftover
  linarith only [hh]

theorem LongRange.mean_floor (h : LongRange p n r s) (m : Model Z)
    (hi : i ≤ r) (ha : a ≤ p) (hj : j ≤ s) :
    3/4*(n:ℝ) ≤ freeMean (tier m p n i a) j := by
  have hh := free_floor m h.hp h.hr (by omega : i ≤ r+1+1) (h.room (by omega : i ≤ r+1) ha)
    (hj.trans h.order_le) (h.base hi ha)
  rw [Nat.cast_mul] at hh
  linarith only [hh,h.three,(by exact_mod_cast hj : (j:ℝ) ≤ s)]

theorem LongRange.keeps (h : LongRange p n r s) (m : Model Z)
    (hi : i ≤ r) (hd : d ≤ p) :
    (1-4/3*loadFactor p n s)*tier m p n i 0 s ≤ tier m p n i d s := by
  have ht := h.leftover
  have hn := h.toReserve.positive
  have hw : (r+1)*p+s < n := by omega
  have hs := step_cost (a:=0) (d:=d) m h.hp h.hr (by omega : i ≤ r+1+1)
    (h.room (by omega : i ≤ r+1) (by omega : 0+d ≤ p)) h.order_le (h.base hi (by omega : 0+d ≤ p)) hw
  rw [zero_add,Nat.cast_mul] at hs
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_right _ (h.room_pos m (by omega) (by omega) (by omega)).le
  apply sub_le_sub_left
  have hv := h.three
  have hh : 0 < (n:ℝ)-((r+1:ℕ):ℝ)*p-s :=
    lt_of_lt_of_le (by positivity) hv
  rw [loadFactor,← mul_div_assoc,div_le_div_iff₀ hh (by positivity)]
  have hd' : (d:ℝ) ≤ p := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (s:ℝ)*n),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (p:ℝ)*s)]

end Patterns.Weighted.AxisFlow
