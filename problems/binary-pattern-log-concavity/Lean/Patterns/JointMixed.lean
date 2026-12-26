import Patterns.JointRate
import Patterns.JointDifference

/-!
# Changing both activity and length

Subtract the column limit before varying the activity. The slope of
this residual, between t and z, tends to zero as z → t and n → ∞.
No comparison of the two speeds is needed.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Axis Filter Topology

variable (c : Center) {t : ℝ}

def residual (z : ℝ) (n : ℕ) := trial c z n - (quotient c).val z 0

theorem residual_eq (ht : 0 < t) :
    ∀ᶠ x in around t, residual c x.1 x.2 =
      1/(x.2:ℝ)*(quotient c).step.val x.1 (1/x.2) := by
  filter_upwards [first_exact c ht,tendsto_snd.eventually (eventually_gt_atTop (0:ℕ))]
    with x hx hn
  rw [← hx,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity : (x.2:ℝ) ≠ 0),one_mul]
  rfl

theorem residual_variation (ht : 0 < t) :
    ∃ r : ℝ × ℕ → ℝ, Tendsto r (around t) (𝓝 0) ∧
      ∀ᶠ x in around t, residual c x.1 x.2 - residual c t x.2 = (x.1-t)*r x := by
  obtain ⟨d,hd,he⟩ := (quotient c).step.factor
    ((quotient c).step_nonzero (quotient_origin c ht.le))
  let a := fun x : ℝ × ℕ => (x.1,1/(x.2:ℝ))
  have ha : Tendsto a (around t) (𝓝 (t,0)) := tendsto_pair t
  have hb : Tendsto (fun x : ℝ × ℕ => 1/(x.2:ℝ)) (around t) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_snd
  have hc := hb.mul (hd.tendsto.comp ha)
  rw [zero_mul] at hc
  refine ⟨fun x => 1/(x.2:ℝ)*d (a x),hc,?_⟩
  have h₀ := (constant_weight t).eventually (residual_eq c ht)
  filter_upwards [residual_eq c ht,tendsto_snd.eventually h₀,ha.eventually he]
    with x hx hy hh
  change residual c t x.2 = 1/(x.2:ℝ)*(quotient c).step.val t (1/x.2) at hy
  change (quotient c).step.val x.1 (1/x.2) - (quotient c).step.val t (1/x.2) =
      (x.1-t)*d (a x) at hh
  rw [hx,hy,← mul_sub,hh,mul_left_comm]

theorem residual_lower (ht : 0 < t) {b : ℝ} (hb : b < 0)
    (h : ∀ᶠ n in atTop, 0 ≤ residual c t n) :
    ∀ᶠ x in around t, t < x.1 → b * (x.1-t) < residual c x.1 x.2 := by
  obtain ⟨r,hr,he⟩ := residual_variation c ht
  filter_upwards [he,hr.eventually_const_lt hb,tendsto_snd.eventually h] with x hx hy hn
  intro hz
  have hh := mul_lt_mul_of_pos_left hy (sub_pos.mpr hz)
  linarith only [hx,hh,hn]

end Patterns.Weighted.Joint
