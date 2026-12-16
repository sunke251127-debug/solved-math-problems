import Patterns.IVLow
import Patterns.IVWords

/-! Transfer exact comparisons of two polynomial columns to literal words. -/

noncomputable section
namespace Patterns.Weighted.Down
open FastMatrix
variable (w : Family)

private theorem counts (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n) :
    (FastMatrix.count n (k+0) (k+1):ℝ) = w.words n k := by
  rw [FastMatrix.count_eq,w.three_count hp hz n k hn]
  simp [Family.index, Family.model, Family.offset, hb, hu]

private theorem square (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n) :
    (denom n 0 1 k:ℝ) = w.words n k^2 := by
  rw [denom,Int.cast_pow,Int.cast_natCast,counts w hb hu hz hp n k hn]

private theorem product (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n k : ℕ) (hn : 1 ≤ n) (hk : 0 < w.words n k) :
    (numer n 0 1 k:ℝ) = w.gap false n k * w.words n k^2 := by
  rw [numer,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Int.cast_sub,
    square w hb hu hz hp n k hn,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    counts w hb hu hz hp n _ hn,counts w hb hu hz hp n _ hn]
  simp only [Family.gap,Bool.false_eq_true,if_false]
  field_simp

private theorem short_step (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n j k : ℕ) (hn : 1 ≤ n) (hj : j%2=1) (hu' : j ≤ 17)
    (hk : j < k) (hk' : k ≤ j+2) (hv : 0 < w.words n k) :
    w.gap false n j < w.gap false n k := by
  have hs := (three_support w hb hu hz hp n k hn).mp hv
  have hj' := (three_support w hb hu hz hp n j hn).mpr (by omega)
  have ht : (0:ℝ) < cross n 0 1 j k := by exact_mod_cast low_odd n j k hj hu' hk hk' hs
  rw [cross,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    product w hb hu hz hp n k hn hv,product w hb hu hz hp n j hn hj',
    square w hb hu hz hp n j hn,square w hb hu hz hp n k hn] at ht
  apply lt_of_mul_lt_mul_right _ (mul_nonneg (sq_nonneg (w.words n j)) (sq_nonneg (w.words n k)))
  linarith only [ht]

theorem short_odd (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n j k : ℕ) (hn : 1 ≤ n) (hj : j%2=1)
    (hk : j < k) (hk' : k < 20) (hv : 0 < w.words n k) :
    w.gap false n j < w.gap false n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h₁ := (three_support w hb hu hz hp n k hn).mp hv
    obtain ⟨i,hi,h₂,h₃⟩ : ∃ i, i%2=1 ∧ i < k ∧ k ≤ i+2 := by
      exact ⟨k-1-k%2,by omega⟩
    have ht := short_step w hb hu hz hp n i k hn hi (by omega) h₂ h₃ hv
    rcases (show j=i ∨ j < i by omega) with rfl|hl
    · exact ht
    exact (ih i h₂ hl (by omega) ((three_support w hb hu hz hp n i hn).mpr (by omega))).trans ht

theorem nine_envelope (hb : w.base=true) (hu : w.start=true) (hz : w.z=1)
    (hp : w.a+w.b=1) (n : ℕ) (hn : 31 ≤ n) :
    w.gap false n 9 < 21/22 * (1+17/((n:ℝ)-30)) := by
  have hk := (three_support w hb hu hz hp n 9 (by omega)).mpr (by omega)
  have h : (0:ℝ) < upperNine n := by exact_mod_cast upper_nine n hn
  rw [upperNine,Int.cast_sub,Int.cast_mul,Int.cast_mul _ (numer _ _ _ _),
      square w hb hu hz hp n 9 (by omega),product w hb hu hz hp n 9 (by omega) hk] at h
  push_cast at h
  have hu' : (31:ℝ) ≤ n := by exact_mod_cast hn
  have hi : 0 < (n:ℝ)-30 := by linarith
  field_simp
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (w.words n 9))
  linarith only [h]

end Patterns.Weighted.Down
