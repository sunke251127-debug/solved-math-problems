import Patterns.AxisFlowCompactPolynomial

/-!
# Large orders at a bounded argument

The decay estimate absorbs both the factor from
changing the activity in the odd row and the cost
of the even boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch

variable {P K k p n j r s : ℕ} {c : Center} {x y z t a b d e f g m u v w : ℝ}

theorem extended_loss (hj : 1000000000000000000 ≤ j)
    (hx : 0 ≤ x) (hu : x ≤ 3000000) :
    ((j:ℝ)+1)^2*loss j x ≤ 1/1000 := by
  have hw := (ratio_range (by norm_num : (0:ℝ) < 10^16)).1
  have h₀ : x ≤ 10^7*ratioRoot (10^16)^2 := by
    norm_num [ratioRoot]
    linarith only [hu]
  have h₁ : x ≤ ratioRoot (10^16)^2*(1+x) := by
    norm_num [ratioRoot]
    linarith only [hu]
  have h₂ := compact_decay hx hw h₀ h₁ j
  have hs := pow_le_pow_left₀ (by positivity) (remote_power hj) 2
  have hl : (j:ℝ)^4*loss j x ≤ 10 := by
    rw [loss,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (pol_pos hx j))]
    apply (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (j:ℝ)^4 by positivity)).trans
    calc
      _ = 10^7*(((j:ℝ)^2*ratioRoot (10^16)^j)^2*pol x j^2) := by ring
      _ ≤ 10^7*((1/1000:ℝ)^2*pol x j^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by norm_num)
      _ = 10*pol x j^2 := by ring
  have ht : (1000:ℝ) ≤ j := by exact_mod_cast (show 1000 ≤ j by omega)
  have hb : 10000*((j:ℝ)+1)^2 ≤ (j:ℝ)^4 := by
    have hm : (0:ℝ) ≤ (j:ℝ)*(j-1000) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht)
    have h : 100*((j:ℝ)+1) ≤ (j:ℝ)^2 := by linarith only [hm,ht]
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  have he : 0 ≤ loss j x := by unfold loss; positivity
  linarith only [hl,mul_le_mul_of_nonneg_right hb he]

theorem compact_loss (hj : 1000000000000000000 ≤ j)
    (hx : 0 ≤ x) (hu : x ≤ 1530650) :
    ((j:ℝ)+1)^2*loss j x ≤ 1/1000 :=
  extended_loss hj hx (hu.trans (by norm_num))

end Patterns.Weighted.AxisFlow
