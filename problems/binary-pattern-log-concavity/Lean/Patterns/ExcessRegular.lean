import Patterns.ExcessProfile

/-!
# The normalized loss when the middle limit is nonzero

The joint limit works at every strictly positive parameter. At
zero it also works directly for the nonsingular parity. The sign
of the constant term of the determinant certifies that parity.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ} {a : ℝ} {e : Bool} {m : ℕ}

theorem zero_nonneg (e : Bool) (m : ℕ) : 0 ≤ value e 0 m := by
  rw [← HermiteRate.middle_eval,HermiteRate.origin]
  exact HermiteRate.middle_coeff _ _ _

theorem regular_zero (hh : 0 < (Hermite.det e m).coeff 0) : value e 0 m ≠ 0 := by
  rw [← HermiteRate.origin,det_value] at hh
  intro he
  rw [he,zero_pow (by decide),zero_sub] at hh
  exact hh.not_ge (neg_nonpos.mpr (mul_nonneg (zero_nonneg _ _) (zero_nonneg _ _)))

theorem loss_as (h : value e a m ≠ 0) :
    HermiteRate.loss e m a =
      4*a^2 * (value e a (m+3)*value e a (m-3)/value e a m^2 - 1) := by
  rw [HermiteRate.loss]
  field_simp

theorem regular (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 a)) (h : value e a m ≠ 0) :
    Tendsto (fun i => rate e (r i) (s i) m (k i:ℝ)⁻¹ (x i))
      atTop (𝓝 (HermiteRate.loss e m a)) := by
  have hl := profile_limit hk (hr.sub 1) (hs.sub 1) hx e (m+3)
  have hm := profile_limit hk hr hs hx e m
  have hu := profile_limit hk (hr.add 1) (hs.add 1) hx e (m-3)
  have hq := (tendsto_const_nhds (x:=(1:ℝ))).add (inverse_limit hk)
  rw [add_zero] at hq
  have hw := (((tendsto_const_nhds (x:=(4:ℝ))).mul (hx.pow 2)).mul hq).mul
    (((hl.mul hu).div (hm.pow 2) (pow_ne_zero 2 h)).sub (tendsto_const_nhds (x:=(1:ℝ))))
  rw [mul_one,← loss_as h] at hw
  exact hw

theorem positive_bound (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 a)) (ha : 0 < a) (hm : 3 ≤ m) (e : Bool) :
    ∀ᶠ i in atTop, rate e (r i) (s i) m (k i:ℝ)⁻¹ (x i) < HermiteRate.peak e :=
  (regular hk hr hs hx (value_pos ha e m).ne').eventually_lt_const (HermiteRate.strict e hm ha)

end Patterns.Weighted.Excess
