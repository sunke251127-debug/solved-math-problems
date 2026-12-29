import Patterns.AxisFlowUlcThrough
import Patterns.AxisFlowUnaryWalk

/-!
# The positive interval at width one

The cost now decreases with the index. A positive entry at the
left and a feasible hit count at the right force positivity of every
strictly intermediate entry, including either choice of boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem one_line_before (hb : b ≤ 1) (hh : n+i < s+r) : hitLine 1 b s n r i = 0 := by
  cases r with
  | zero => exact unary_before (by omega)
  | succ r =>
    rw [hitLine,Space.term,unary_before (by omega : n+i < b+s+(r+1)),zero_add]
    rcases (by omega : b = 0 ∨ b = 1) with h|h
    · rw [h,Nat.cast_zero,zero_mul]
    rw [unary_before (by omega : n+i < b+s+r),mul_zero]

theorem one_line_room (hb : b ≤ 1) (hh : 0 < hitLine 1 b s n r i) :
    2*i ≤ r ∧ s+r ≤ n+i := by
  constructor
  · by_contra! he
    exact hh.ne' (Space.term_over he _ _ _ _ _)
  by_contra! he
  exact hh.ne' (one_line_before hb he)

theorem one_line_open (hb : b ≤ 1) (hi : 2*i ≤ r) (hh : s+r < n+i) :
    0 < hitLine 1 b s n r i := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : b+s+r ≤ n+i)
  have hu : 0 < Space.core 1 s n r i b := by
    rw [unary_core hl]
    exact mul_pos (by exact_mod_cast Nat.choose_pos (by omega : i ≤ r-i))
      (by exact_mod_cast Nat.choose_pos (by omega : l ≤ s+l))
  cases r with
  | zero => exact hu
  | succ r =>
    rw [hitLine,Space.term]
    exact add_pos_of_pos_of_nonneg hu (mul_nonneg (Nat.cast_nonneg _) (Space.core_nn _ _ _ _ _ _))

theorem one_line_interval (hb : b ≤ 1) (s n r : ℕ) : IntervalRow (hitLine 1 b s n r) := by
  intro i j k hij hjk hi hk
  rcases hij.eq_or_lt with h|h
  · rwa [← h]
  have hu := (one_line_room hb hi).2
  have hv := (one_line_room hb hk).1
  exact one_line_open hb (by omega) (by omega)

end Patterns.Weighted.AxisFlow
