import Patterns.AxisPressureMode

/-!
# The log of the largest normalized term is sublinear

The constants in the length bounds and the number of
admissible scores only contribute logarithmic errors.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Filter Topology

theorem log_count :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,pow_one,one_mul,Nat.cast_succ,← sub_eq_add_neg,
    add_sub_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp h

theorem log_sandwich {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hf : ∀ n, 1 ≤ n → 0 < f n)
    (h : ∀ n : ℕ, 1 ≤ n → a ≤ ((n:ℝ)+1) * f n ∧ f n ≤ b) :
    Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 0) := by
  have small (u : ℝ) : Tendsto (fun n : ℕ => u / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (small (Real.log a)).sub log_count
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (small (Real.log b))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ht := Real.log_le_log ha (h n hn).1
    rw [Real.log_mul (by positivity) (hf n hn).ne'] at ht
    change Real.log a / (n:ℝ) - Real.log ((n:ℝ)+1)/n ≤ Real.log (f n)/n
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [ht]) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_right (Real.log_le_log (hf n hn) (h n hn).2) (by positivity)

variable {Z : ℝ} (m : Model Z) {p : ℕ} {x : ℝ}

def score (p : ℕ) (x : ℝ) (n : ℕ) :=
  (mode m p (price p m.z x) n:ℝ) / n

def height (p : ℕ) (x : ℝ) (n : ℕ) :=
  Real.log (peak m p (price p m.z x) n * x^n) / n

theorem height_limit (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < m.z) :
    Tendsto (height m p x) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,_,he⟩ := bounds m hp hx h hz
  let t := price p m.z x
  have ht : 0 < t := price_pos hp hx h hz
  apply log_sandwich (f:=fun n => peak m p t n * x^n) (b:=b) ha
  · exact fun n _ => mul_pos (zero_lt_one.trans_le (peak_one m p t n)) (pow_pos hx n)
  intro n hn
  have hl := (he n hn).1.trans (mul_le_mul_of_nonneg_right
    (total_le m p t n) (pow_nonneg hx.le n))
  rw [mul_assoc] at hl
  exact ⟨hl,(mul_le_mul_of_nonneg_right (peak_le m p n ht) (pow_nonneg hx.le n)).trans
    (he n hn).2⟩

end Patterns.Weighted.AxisPressure
