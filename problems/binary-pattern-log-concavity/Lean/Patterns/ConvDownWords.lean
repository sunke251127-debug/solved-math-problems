import Patterns.ConvDownTest
import Patterns.ConvPattern

/-! Exact changes at odd total scores for two equal word lengths.
Each of the two extra patterns can independently be 100 or 110. -/

noncomputable section
namespace Patterns.Conv.TwoDown
open Finset Weighted

/-- A false flag selects 100, a true flag selects 110. -/
def family (flag : Bool) : Family :=
  ⟨false, true, flag.toNat, (!flag).toNat, by cases flag <;> decide, 1,
    by norm_num, by norm_num⟩

def words (x y : Bool) (n : ℕ) :=
  convolve ((family x).words n) ((family y).words n)

private theorem single_count (x : Bool) (n k : ℕ) (hn : 1 ≤ n) :
    (family x).words n k = (M n (k+1) k : ℝ) := by
  rw [(family x).three_count (by cases x <;> rfl) rfl n k hn]
  rfl

theorem words_eq (x y : Bool) (n k : ℕ) (hn : 1 ≤ n) :
    words x y n k = (pair n k : ℝ) := by
  simp only [words, convolve, single_count _ _ _ hn, pair_eq, Nat.cast_sum, Nat.cast_mul]

theorem support (x y : Bool) (n k : ℕ) (hn : 1 ≤ n) :
    0 < words x y n k ↔ 3*((k+1)/2)+1 ≤ 2*n := by
  rw [words_eq x y n k hn, Nat.cast_pos, pair_eq, sum_pos_iff]
  constructor
  · rintro ⟨i,hi,hm⟩
    have := mem_range.mp hi
    have ha := (Shifted.M_pos _ _ _).mp (Nat.pos_of_mul_pos_right hm)
    have hb := (Shifted.M_pos _ _ _).mp (Nat.pos_of_mul_pos_left hm)
    have h : (k+1)/2 ≤ i ∨ (k+1)/2 ≤ k-i := by omega
    rcases h with h|h <;> omega
  · intro h
    exact ⟨k/2, mem_range.mpr (by omega), Nat.mul_pos
      ((Shifted.M_pos _ _ _).mpr (by omega)) ((Shifted.M_pos _ _ _).mpr (by omega))⟩

theorem gap_sign (x y : Bool) (n k : ℕ) (hn : 1 ≤ n)
    (hs : 0 < words x y n k) :
    (1 < gap 0 (words x y n) k ↔ 0 < delta n k) ∧
    (gap 0 (words x y n) k < 1 ↔ delta n k < 0) := by
  have he : (gap 0 (words x y n) k - 1) * words x y n k ^ 2 = (delta n k : ℝ) := by
    have hp := hs
    rw [words_eq x y n k hn] at hp
    simp only [gap, words_eq x y n _ hn, delta]
    push_cast
    field_simp
    ring
  have hp := pow_pos hs 2
  have hpos := mul_pos_iff_of_pos_right (a := gap 0 (words x y n) k - 1) hp
  have hneg := mul_pos_iff_of_pos_right (a := -(gap 0 (words x y n) k - 1)) hp
  rw [he, sub_pos] at hpos
  rw [neg_mul, he, neg_pos, neg_pos, sub_neg] at hneg
  constructor
  · simpa using hpos.symm
  · simpa using hneg.symm

/-- No smaller positive odd column exhibits a loss. -/
theorem small_odd (x y : Bool) (n k : ℕ) (hn : 1 ≤ n) (hk : k = 1 ∨ k = 3 ∨ k = 5)
    (hs : 0 < words x y n k) : 1 < gap 0 (words x y n) k := by
  apply (gap_sign _ _ _ _ hn hs).1.mpr
  rw [support x y n k hn] at hs
  rcases hk with rfl | rfl | rfl
  · exact positive1 n (by omega)
  · exact positive3 n (by omega)
  · exact positive5 n (by omega)

/-- At total score seven, the first violation is at length 246127. -/
theorem seven (x y : Bool) (n : ℕ) (hn : 7 ≤ n) :
    0 < words x y n 7 ∧ (1 < gap 0 (words x y n) 7 ↔ n < 246127) ∧
    (gap 0 (words x y n) 7 < 1 ↔ 246127 ≤ n) := by
  have h : 1 ≤ n := by omega
  have hs := (support x y n 7 h).mpr (by omega)
  obtain ⟨a,b⟩ := gap_sign x y n 7 h hs
  rw [a,b]
  exact ⟨hs,transition₇ n hn⟩

/-- The higher score nine crosses the threshold at a shorter length. -/
theorem nine (x y : Bool) (n : ℕ) (hn : 8 ≤ n) :
    0 < words x y n 9 ∧ (1 < gap 0 (words x y n) 9 ↔ n < 178726) ∧
    (gap 0 (words x y n) 9 < 1 ↔ 178726 ≤ n) := by
  have h : 1 ≤ n := by omega
  have hs := (support x y n 9 h).mpr (by omega)
  obtain ⟨a,b⟩ := gap_sign x y n 9 h hs
  rw [a,b]
  exact ⟨hs,transition₉ n hn⟩

end Patterns.Conv.TwoDown
