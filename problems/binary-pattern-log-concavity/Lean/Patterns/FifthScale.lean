import Patterns.FifthReverse

/-!
# Removing the zero of the leading coefficient

Divide the shifted septic at z and t by z − t as a polynomial,
including z = t. All its nonconstant coefficients in z − 34 are
positive. The factor removed from the top row thus has positive
coefficient at the root, with no appeal to numerical precision.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Horner

/-- Divided difference of the (n+1)-st power, extended to equal arguments. -/
def powers (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => b^(n+1) + a*powers a b n

private theorem powers_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ powers a b n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => rw [powers]; positivity

@[local fun_prop] theorem powers_diff (a : ℝ) (n : ℕ) :
    Differentiable ℝ (fun b => powers a b n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih => simp only [powers]; fun_prop

def quotient (t z : ℝ) : ℝ :=
  let p := powers (t-34) (z-34)
  22690342080 + 3815732256*p 1 + 259818032*p 2 + 9356824*p 3 +
    188676*p 4 + 2022*p 5 + 9*p 6

theorem quotient_mono : MonotoneOn (fun z => quotient z z) (Set.Ici 34) := by
  intro a ha b hb hab
  have hp : 0 ≤ a-34 := sub_nonneg.mpr ha
  have hq : 0 ≤ b-34 := sub_nonneg.mpr hb
  have hpow (n : ℕ) : powers (a-34) (a-34) n ≤ powers (b-34) (b-34) n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [powers]
      exact add_le_add (by gcongr)
        (mul_le_mul (by gcongr) ih (powers_nonneg hp hp _) hq)
  simp only [quotient]
  gcongr <;> apply hpow

set_option maxHeartbeats 1100000 in
theorem quotient_eq (t z : ℝ) :
    septic z - septic t = (z-t)*quotient t z := by
  simp only [septic,quotient,powers]
  ring

/-- The top row is −(z−t)·scale t z at the septic root. -/
def scale (t z : ℝ) := (z+4)*(3*z+4)*quotient t z / z^9

variable {t z : ℝ}

theorem scale_pos (ht : 0 < t) (he : septic t = 0) (hz : t ≤ z) : 0 < scale t z := by
  have h₀ : 0 ≤ t-34 := by linarith only [(enclosure ht he).1]
  have h₁ : 0 ≤ z-34 := by linarith
  have h₂ := ht.trans_le hz
  have hp := powers_nonneg h₀ h₁
  have hq : 0 < quotient t z := by
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    have h6 := hp 6
    simp only [quotient]
    positivity
  unfold scale
  positivity

theorem scale_diff (t : ℝ) (hz : 0 < z) : DifferentiableAt ℝ (scale t) z := by
  have h (n : ℕ) : Differentiable ℝ (fun y => powers (t-34) (y-34) n) :=
    (powers_diff (t-34) n).comp (differentiable_id.sub (differentiable_const _))
  have hq : Differentiable ℝ (quotient t) := by
    unfold quotient
    dsimp only
    fun_prop
  unfold scale
  fun_prop (disch := positivity)

set_option maxHeartbeats 700000 in
theorem top_row (he : septic t = 0) (hz : 0 < z) :
    eval r22 (1/z) = -(z-t)*scale t z := by
  have h : septic z = (z-t)*quotient t z := by simpa only [he,sub_zero] using quotient_eq t z
  calc
    _ = -(z+4)*(3*z+4)*septic z/z^9 := by
      norm_num [eval,r22,septic]
      field_simp
      ring
    _ = _ := by rw [h,scale]; ring

theorem next_row (ht : 0 < t) (he : septic t = 0) :
    0 < eval r21 (1/t) := by
  have hw : t < 37 := by linarith only [(enclosure ht he).2]
  exact (show 0 < eval r21 (1/37) by norm_num [eval,r21]).trans_le
    (eval_mono r21 (by norm_num : (1:ℝ)/37 ∈ Set.Ici 0) (show 0 ≤ 1/t by positivity)
      (div_le_div_of_nonneg_left zero_le_one ht hw.le))

end Patterns.Weighted.Fifth.Steps
