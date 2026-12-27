import Patterns.ExcessLeading

/-!
# A diverging scale gives an eventual strict comparison

The common powers of x cancel. The remaining ratio is strictly
less than one, so the loss is eventually negative even though
we only need an upper bound.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ} {m : ℕ}

theorem degree_eq (e : Bool) (hm : 3 ≤ m) :
    degree e (m+3) + degree e (m-3) = degree e m * 2 := by
  cases e <;> simp only [degree,Bool.false_eq_true,if_false,if_true] <;> omega

theorem cancel_divisions (a b c u v w : ℝ) (hv : v ≠ 0) (hw : u*w=v^2) :
    (a/u)*(c/w)/(b/v)^2 = a*c/b^2 := by
  rw [div_mul_div_comm,div_pow,hw,div_div_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero 2 hv)]

theorem high_quotient (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop atTop) (e : Bool) (hm : 3 ≤ m) :
    Tendsto (fun i => quotientAt e (r i) (s i) m (k i:ℝ)⁻¹ (x i)) atTop
      (𝓝 (lead e (m+3) * lead e (m-3) / lead e m ^ 2)) := by
  have ha := high_profile hk (hr.sub 1) (hs.sub 1) hx e (m+3)
  have hb := high_profile hk hr hs hx e m
  have hc := high_profile hk (hr.add 1) (hs.add 1) hx e (m-3)
  apply ((ha.mul hc).div (hb.pow 2) (pow_ne_zero 2 (lead_pos e m).ne')).congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
  apply cancel_divisions _ _ _ _ _ _ (pow_ne_zero _ hi.ne')
  rw [← pow_add,← pow_mul,degree_eq e hm]

theorem high_negative (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop atTop) (e : Bool) (hm : 3 ≤ m) :
    ∀ᶠ i in atTop, rate e (r i) (s i) m (k i:ℝ)⁻¹ (x i) < 0 := by
  have hh := (div_lt_one (sq_pos_of_pos (lead_pos e m))).mpr (lead_compare e hm)
  filter_upwards [(high_quotient hk hr hs hx e hm).eventually_lt_const
    hh,hx.eventually (eventually_gt_atTop 0)] with i he hi
  unfold rate
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr he)

end Patterns.Weighted.Excess
