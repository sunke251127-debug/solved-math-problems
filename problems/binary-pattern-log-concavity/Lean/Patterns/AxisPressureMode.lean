import Patterns.AxisPressureBounds

/-!
# A maximizing score with no uniqueness assumption

The largest term is within a factor n+1 of the entire tilted
sum. Scores greater than n contribute zero even when the extra
weight is positive.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure

open Finset

variable {Z : ℝ} (m : Model Z) {p n k : ℕ} {x t : ℝ}

def term (p : ℕ) (t : ℝ) (n k : ℕ) := mainRow m p n k * t^k

private theorem attain (p : ℕ) (t : ℝ) (n : ℕ) :
    ∃ j ∈ range (n+1), ∀ i ∈ range (n+1), term m p t n i ≤ term m p t n j :=
  exists_max_image _ _ ⟨0,mem_range.mpr (by omega)⟩

def mode (p : ℕ) (t : ℝ) (n : ℕ) := (attain m p t n).choose
def peak (p : ℕ) (t : ℝ) (n : ℕ) := term m p t n (mode m p t n)

theorem mode_le (p : ℕ) (t : ℝ) (n : ℕ) : mode m p t n ≤ n :=
  Nat.le_of_lt_succ (mem_range.mp (attain m p t n).choose_spec.1)

theorem peak_one (p : ℕ) (t : ℝ) (n : ℕ) : 1 ≤ peak m p t n := by
  have h := (attain m p t n).choose_spec.2 0 (mem_range.mpr (by omega))
  simpa only [term,zero_score,pow_zero,mul_one] using h

theorem term_le (p : ℕ) (t : ℝ) (n k : ℕ) :
    term m p t n k ≤ peak m p t n := by
  rcases le_or_gt k n with h|h
  · exact (attain m p t n).choose_spec.2 k (mem_range.mpr (by omega))
  rw [term,main_out m p h,zero_mul]
  exact zero_le_one.trans (peak_one m p t n)

theorem mode_pos (p n : ℕ) (ht : 0 < t) : 0 < mainRow m p n (mode m p t n) :=
  pos_of_mul_pos_left (show 0 < mainRow m p n (mode m p t n) * t^(mode m p t n) from
    zero_lt_one.trans_le (peak_one m p t n)) (pow_nonneg ht.le _)

theorem peak_le (p n : ℕ) (ht : 0 < t) : peak m p t n ≤ total m p t n :=
  single_le_sum (f:=term m p t n)
    (fun i _ => mul_nonneg (main_nn m p n i) (pow_nonneg ht.le _))
    (mem_range.mpr (Nat.lt_succ_of_le (mode_le m p t n)))

theorem total_le (p : ℕ) (t : ℝ) (n : ℕ) :
    total m p t n ≤ ((n:ℝ)+1) * peak m p t n := by
  have h := sum_le_sum (s:=range (n+1)) (fun i _ => term_le m p t n i)
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h

end Patterns.Weighted.AxisPressure
