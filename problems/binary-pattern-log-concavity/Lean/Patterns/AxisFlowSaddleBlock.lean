import Patterns.AxisFlowSaddleRate

/-!
# A block of short ordinary steps

The first j powers dominate j times their last
term. The same geometric sum absorbs a factor
of one minus the radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem step_lower (j : ℕ) (hx : 0 < x) (hu : x < 1) :
    j*x^j*(1-x) ≤ x*(1-x^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,mul_nonneg (show 0 ≤ (j:ℝ)*x^j by positivity) (sq_nonneg (1-x))]

theorem sixth_step (hp : 55 ≤ p) (hj : j = p/6) (hx : 0 < x) (hu : x < 1)
    (hz : 0 < z) : p*x^j ≤ 7*Density.gap p z x ∧ p*(1-x)*x^j ≤ 7 := by
  have hm : (p:ℝ) ≤ 7*j := by exact_mod_cast (by omega : p ≤ 7*j)
  have hh : (p:ℝ)*x^j*(1-x) ≤ 7*(x*(1-x^j)) := by
    linarith only [step_lower j hx hu,mul_le_mul_of_nonneg_right hm
      (mul_nonneg (pow_pos hx j).le (sub_pos.mpr hu).le)]
  have hw : x*(1-x^j) ≤ x*(1-x^p) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_of_le_one hx.le hu.le (by omega : j ≤ p)) _) hx.le
  have hd : Density.words p x ≤ Density.gap p z x :=
    (div_le_one (Density.gap_pos hx hz)).mp (Density.share_bounds (by omega : 0 < p) hx hu hz).2.le
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 7))
    rw [Density.words,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hu)]
    linarith only [hw,hh]
  linarith only [hh,hu,mul_nonneg hx.le (pow_pos hx j).le]

theorem monomer_penalty (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    (1-Density.share p x z)*Density.gap p z x^2 ≤ 4*z*x^p := by
  obtain ⟨he,hf⟩ := Density.share_bounds hp hx hu hz
  have hh : Density.share p x z*Density.gap p z x = Density.words p x :=
    div_mul_cancel₀ _ (Density.gap_pos hx hz).ne'
  have ht := mul_nonneg (mul_nonneg he.le (sub_pos.mpr hf).le) (sq_nonneg (Density.gap p z x))
  linarith only [ht,saddle_identity p hx hz,congrArg (fun t => t^2) hh]

end Patterns.Weighted.AxisFlow
