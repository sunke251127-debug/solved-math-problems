import Patterns.AxisBandMoment

/-!
# Mean and variance of extra hits in one row

The zero denominator convention is used only in the definitions.
Differentiation of the mean and the variance estimates below
require the stated positive row.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint

variable {i : ℕ} {c : Center} {z : ℝ}

def mean (c : Center) (i : ℕ) (z : ℝ) := raw c i 1 z / c.row z i

def variance (c : Center) (i : ℕ) (z : ℝ) :=
  raw c i 2 z / c.row z i - mean c i z ^ 2

def ceiling (c : Center) (i : ℕ) := (i + rowShift c)/2

private theorem sum_le (n : ℕ) (f g : List Bool → ℝ) (h : ∀ w, f w ≤ g w) :
    sumWords n f ≤ sumWords n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    exact ih (fun w => f (false::w)+f (true::w)) (fun w => g (false::w)+g (true::w))
      fun w => add_le_add (h (false::w)) (h (true::w))

theorem raw_nonneg (c : Center) (i r : ℕ) (hz : 0 ≤ z) : 0 ≤ raw c i r z := by
  unfold raw
  rw [← sw_zero (c.n-1)]
  apply sum_le
  intro w
  unfold mark
  split <;> positivity

theorem raw_upper (c : Center) (i r : ℕ) (hz : 0 ≤ z) :
    raw c i (r+1) z ≤ ceiling c i * raw c i r z := by
  unfold raw
  rw [← sw_mul]
  apply sum_le
  intro w
  rw [pow_succ',mul_assoc]
  unfold mark
  split
  · next h =>
    have hh : extra c w ≤ ceiling c i := by
      have ht : extra c w ≤ baseHits c w + rowShift c := hits_le c w
      unfold ceiling
      omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)
  simp

theorem mean_bounds (c : Center) (i : ℕ) (hz : 0 ≤ z) :
    0 ≤ mean c i z ∧ mean c i z ≤ ceiling c i := by
  have h := raw_upper c i 0 hz
  rw [raw_zero] at h
  refine ⟨div_nonneg (raw_nonneg c i 1 hz) (c.row_nonneg i hz),?_⟩
  rcases (c.row_nonneg i hz).eq_or_lt with e|e
  · simp [mean,← e]
  exact (div_le_iff₀ e).mpr h

theorem mean_deriv (hz : 0 < z) (hi : 0 < c.row z i) :
    HasDerivAt (mean c i) (variance c i z / z) z := by
  have he : variance c i z / z =
      (raw c i 2 z / z * c.row z i - raw c i 1 z * (raw c i 1 z / z)) /
        c.row z i ^ 2 := by
    unfold variance mean
    field_simp
    <;> ring
  rw [he]
  exact (raw_deriv c i 1 hz).fun_div (row_deriv c i hz) hi.ne'

theorem variance_upper (c : Center) (i : ℕ) (hz : 0 ≤ z) :
    variance c i z ≤ mean c i z * (ceiling c i - mean c i z) := by
  have h := div_le_div_of_nonneg_right (raw_upper c i 1 hz) (c.row_nonneg i hz)
  rw [mul_div_assoc] at h
  unfold variance mean
  linarith only [h]

private theorem square (c : Center) (i : ℕ) (hz : 0 ≤ z) (a : ℝ) :
    2*a*raw c i 1 z ≤ raw c i 2 z + a^2 * c.row z i := by
  rw [← raw_zero c i z]
  unfold raw
  rw [← sw_mul,← sw_mul,← sw_add]
  apply sum_le
  intro w
  have h : 0 ≤ mark z i (baseHits c w) (extra c w) := by
    unfold mark
    split <;> positivity
  linarith only [mul_nonneg (sq_nonneg ((extra c w:ℝ)-a)) h]

theorem variance_nonneg (hz : 0 ≤ z) (hi : 0 < c.row z i) : 0 ≤ variance c i z := by
  have h := square c i hz (mean c i z)
  have he : mean c i z * c.row z i = raw c i 1 z := div_mul_cancel₀ _ hi.ne'
  rw [variance,sub_nonneg,le_div_iff₀ hi]
  have h' := congrArg (fun t => mean c i z * t) he
  dsimp only at h'
  linarith only [h,h']

theorem variance_quarter (c : Center) (i : ℕ) (hz : 0 ≤ z) :
    variance c i z ≤ (ceiling c i : ℝ)^2 / 4 := by
  apply (variance_upper c i hz).trans
  nlinarith only [sq_nonneg ((ceiling c i : ℝ) - 2 * mean c i z)]

end Patterns.Weighted.AxisBand
