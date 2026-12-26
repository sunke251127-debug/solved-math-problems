import Patterns.FifthSpeed

/-!
# A rational bracket for the asymptotic speed

The bounds use the root enclosure and separate monotonicities of
the reciprocal row, the power of t and the positive denominator.
-/

noncomputable section
namespace Patterns.Weighted.Fifth.Steps
open Set Horner

def divisor (t : ℝ) := (t+4)*(3*t+4)*quotient t t

private def lo : ℝ := 3440365248857920037/10^17
private def hi : ℝ := 3440365248857920038/10^17
private def lower : ℝ := 53137186119469/10^11
private def upper : ℝ := 53137186119470/10^11

private theorem lower_cert : lower * divisor hi < eval r21 (1/hi) * lo^9 := by
  norm_num [lower,divisor,lo,hi,eval,r21,quotient,powers]

private theorem upper_cert : eval r21 (1/lo) * hi^9 < upper * divisor lo := by
  norm_num [upper,divisor,lo,hi,eval,r21,quotient,powers]

private theorem divisor_mono : MonotoneOn divisor (Ici 34) := by
  intro a ha b hb hab
  have h : 0 ≤ quotient a a := by
    refine le_trans ?_ (quotient_mono (show (34:ℝ) ∈ Ici 34 by simp) ha ha)
    norm_num [quotient,powers]
  have hp : 0 ≤ b := le_trans (by norm_num) hb
  exact mul_le_mul (by have : 0 ≤ a := le_trans (by norm_num) ha; gcongr)
    (quotient_mono ha hb hab) h (by positivity)

variable {t : ℝ}

theorem divisor_pos (ht : 0 < t) (he : septic t = 0) : 0 < divisor t :=
  (div_pos_iff_of_pos_right (pow_pos ht 9)).mp (scale_pos ht he le_rfl)

theorem speed_formula (t : ℝ) :
    speed t = eval r21 (1/t) * t^9 / divisor t := by
  have h : scale t t = divisor t / t^9 := rfl
  rw [speed,mainTerm,h,div_div_eq_mul_div]

theorem speed_bracket (ht : 0 < t) (he : septic t = 0) :
    53137186119469/10^11 < speed t ∧ speed t < 53137186119470/10^11 := by
  have hl : lo < t := (enclosure ht he).1
  have hr : t < hi := (enclosure ht he).2
  have hl' : (34:ℝ) ≤ lo := by norm_num [lo]
  have ht' := hl'.trans hl.le
  have hr' := ht'.trans hr.le
  have h₀ : 0 < lo := by norm_num [lo]
  have h₁ := ht.trans hr
  have h₂ : 0 < eval r21 (1/hi) := by norm_num [eval,r21,hi]
  have hd := divisor_pos ht he
  rw [speed_formula t,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (divisor_mono ht' hr' hr.le)
      (show 0 ≤ lower by norm_num [lower])) (lower_cert.trans_le ?_)
    exact mul_le_mul (eval_mono r21 (show 0 ≤ 1/hi by positivity)
      (show 0 ≤ 1/t by positivity) (div_le_div_of_nonneg_left zero_le_one ht hr.le))
      (by gcongr) (by positivity) (next_row ht he).le
  · refine lt_of_le_of_lt ?_ (upper_cert.trans_le
      (mul_le_mul_of_nonneg_left (divisor_mono hl' ht' hl.le)
        (show 0 ≤ upper by norm_num [upper])))
    exact mul_le_mul (eval_mono r21 (show 0 ≤ 1/t by positivity)
      (show 0 ≤ 1/lo by positivity) (div_le_div_of_nonneg_left zero_le_one h₀ hl.le))
      (by gcongr) (by positivity) (by norm_num [eval,r21,lo])

end Patterns.Weighted.Fifth.Steps
