import Patterns.AxisFlowFarAverage

/-!
# Negativity at the signed level

Apply the signed mean inequality to the actual
three neighboring coefficients. The saddle
transformation preserves the strict sign.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure LocalAxis Joint Low Switch MeasureTheory Finset

variable {P K m p k n j r i s : ℕ} {c : Center} {x y z a b d e t u v w q g l R H M S L N C E Q : ℝ}
  {X Y Z U V F D G A B J W T : ℂ} {f : ℝ → ℝ}

open scoped Real

theorem far_test_sign {k r l h m : ℝ} (hr : 1 ≤ r) (hk : r ≤ k) (hk' : k ≤ r+1)
    (hb : -2 ≤ b) (ht : b ≤ 1) (ha : 0 < a)
    (hl : 0 ≤ l) (hm : 0 < m) (hh : 0 ≤ h)
    (hc : k*(1-l*h/m^2) ≤ b) (hd : 4/r < d) :
    -r*a*l+(2*r-(b+d))*m+(-r/a)*h < 0 := by
  let u := a*l/m
  let v := h/a/m
  have he : u*v = l*h/m^2 := by
    dsimp [u,v]
    field_simp <;> ring
  have hs := far_average hr hk hk' hb ht (by dsimp [u]; positivity : 0 ≤ u)
    (by dsimp [v]; positivity : 0 ≤ v) (by rw [he]; exact hc)
  have hi := hs.trans_lt (add_lt_add_of_le_of_lt (le_refl b) hd)
  calc
    _ = (2*r*(1-(u+v)/2)-(b+d))*m := by
      dsimp [u,v]
      field_simp <;> ring
    _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hi) hm

theorem FarCandidate.signed_negative (h : FarCandidate P K c z x b) :
    pulseArea c z x (farLevel P K z) < 0 := by
  have hz := h.data.weight
  obtain ⟨hx,hu⟩ := h.data.center.1
  have hi := h.obstacle.1.1.rows.2.1
  have ha := Density.base_pos (show 0 < c.p from c.hp) hx hu hz
  obtain ⟨hs,hr,hv⟩ := slot_range c
  have hh : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (by omega : slotsAt c ≤ c.k+1)
  have hk : (c.k:ℝ)+1 ≤ (slotsAt c:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hs 1
  have hd : 4/(slotsAt c:ℝ) < 1/10^12 := by
    rw [div_lt_iff₀ (slots_pos c)]
    linarith only [h.data.size]
  obtain ⟨hb,ht,hg⟩ := h.level
  apply h.data.center.pulse_neg hz
  rw [testAt,test_value c hz.le hx hu]
  exact mul_neg_of_neg_of_pos
    (far_test_sign (by linarith only [h.data.size]) hh hk hb ht ha
      (c.row_nonneg _ hz.le) hi (c.row_nonneg _ hz.le) hg hd) (pow_pos hx _)

end Patterns.Weighted.AxisFlow
