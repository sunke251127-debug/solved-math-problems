import Patterns.ThresholdWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The adjacent difference in column three has only one possible sign change.
Dividing by the fifth power of the weight makes the coefficients easy to
compare throughout the interval [22/5, 9/2]. -/

noncomputable section
namespace Patterns.Weighted.Threshold

def quartic (z : ℝ) := 4*z^4-10*z^3-30*z^2-16*z-3

def lead (u : ℝ) := 8-16*u-70*u^2-62*u^3-22*u^4-3*u^5
def c5 (u : ℝ) := -152+568*u+1578*u^2+1108*u^3+318*u^4+35*u^5
def c4 (u : ℝ) := -1016+6832*u+13034*u^2+6738*u^3+1354*u^4+93*u^5
def c3 (u : ℝ) := -2120+38008*u+48526*u^2+15728*u^3+1554*u^4+29*u^5
def c2 (u : ℝ) := 5536+102256*u+76872*u^2+9028*u^3-656*u^4-96*u^5
def c1 (u : ℝ) := 31360+113920*u+32960*u^2-4464*u^3-1152*u^4-64*u^5
def c0 (u : ℝ) := 38400+19200*u

def lower (x u : ℝ) :=
  c5 u*x^5+c4 u*x^4+c3 u*x^3+c2 u*x^2+c1 u*x+c0 u

theorem lead_eq {z : ℝ} (hz : 0 < z) :
    z^5 * lead z⁻¹ = (2*z+1)*quartic z := by
  unfold lead quartic
  field_simp
  ring

set_option maxHeartbeats 2400000 in
theorem step_eq (x : ℝ) {z : ℝ} (hz : 0 < z) :
    step x z = z^5 * (lead z⁻¹*x^6 - lower x z⁻¹) := by
  unfold step center numerator left right lead lower c5 c4 c3 c2 c1 c0
  field_simp
  ring

private theorem pow_step (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    v^n - u^n ≤ n*(v-u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hvn : v^n ≤ 1 := pow_le_one₀ (hu.trans huv) hv
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right hvn (sub_nonneg.mpr huv)
    have h' := mul_le_mul_of_nonneg_right ih hu
    have h'' := mul_le_mul_of_nonneg_right (huv.trans hv)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr huv))
    linarith

theorem coefficients_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    lead v ≤ lead u ∧ c5 u ≤ c5 v ∧ c4 u ≤ c4 v ∧ c3 u ≤ c3 v ∧
    c2 u ≤ c2 v ∧ c1 u ≤ c1 v := by
  have h2 := pow_le_pow_left₀ hu huv 2
  have h3 := pow_le_pow_left₀ hu huv 3
  have h4 := pow_le_pow_left₀ hu huv 4
  have h5 := pow_le_pow_left₀ hu huv 5
  have b3 := pow_step 3 hu huv hv
  have b4 := pow_step 4 hu huv hv
  have b5 := pow_step 5 hu huv hv
  norm_num at b3 b4 b5
  unfold lead c5 c4 c3 c2 c1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem coefficients_pos {u : ℝ} (hu : 2/9 ≤ u) (hv : u ≤ 1) :
    0 < c5 u ∧ 0 < c4 u ∧ 0 < c3 u ∧ 0 < c2 u ∧ 0 < c1 u ∧ 0 < c0 u := by
  obtain ⟨_,b,c,d,e,f⟩ := coefficients_mono (by norm_num) hu hv
  exact ⟨lt_of_lt_of_le (by norm_num [c5]) b, lt_of_lt_of_le (by norm_num [c4]) c,
    lt_of_lt_of_le (by norm_num [c3]) d, lt_of_lt_of_le (by norm_num [c2]) e,
    lt_of_lt_of_le (by norm_num [c1]) f, by unfold c0; linarith⟩

end Patterns.Weighted.Threshold
