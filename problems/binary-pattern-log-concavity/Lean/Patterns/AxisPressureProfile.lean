import Patterns.AxisPressureSecant

/-!
# Any tail of finite gap bounds forces the density bound

The derivative of the two-radius comparison at the initial
radius gives D times the variance at most the squared mean.
This gives an upper obstruction without a local limit theorem.
-/

noncomputable section
namespace Patterns.Weighted.AxisPressure
open Density Filter Topology Set

variable {Z : ℝ} {m : Model Z} {p K : ℕ} {x D : ℝ}

theorem Rows.variance (h : Rows m p K D) (hp : 2 ≤ p) (hz : 0 < m.z) (hd : 0 < D)
    (hx : 0 < x) (hx' : x < 1) :
    D * spread p x (share p x m.z) ≤ speed p m.z x ^ 2 := by
  let u := speed p m.z
  let B := base p m.z
  let f (y : ℝ) := D * B x * (u y - u x) - u y * (B y - B x)
  have hp' : 0 < p := by omega
  have hu : HasDerivAt u (spread p x (share p x m.z)/x) x :=
    slope_deriv hp' hx hx' hz
  have hb : HasDerivAt B (u x * B x / x) x := base_deriv hp' hx hx' hz
  have hf := ((hu.sub_const (u x)).const_mul (D * B x)).sub (hu.mul (hb.sub_const (B x)))
  have he : f x = 0 := by simp [f]
  have hl : ∀ᶠ y in 𝓝[>] x, f y ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hx'] with y hy
    exact sub_nonpos.mpr (h.secant hp hz hd hx hy.1 hy.2)
  have ht := right_test (f:=f) hf he hl
  rw [sub_self,mul_zero,zero_add,sub_nonpos] at ht
  have hB : 0 < B x := base_pos hp' hx hx' hz
  change D * spread p x (share p x m.z) ≤ u x ^ 2
  field_simp at ht
  <;> linarith only [ht]

theorem Rows.profile (h : Rows m p K D) (hp : 2 ≤ p) (hz : 0 < m.z)
    (hx : 0 < x) (hx' : x < 1) : D ≤ Density.profile p x m.z := by
  have hp' : 0 < p := by omega
  have he := share_bounds hp' hx hx' hz
  have hv := spread_pos hp' hx hx' he.1 he.2
  rw [Density.profile,le_div_iff₀ hv]
  rcases le_or_gt D 0 with hd|hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd hv.le).trans (sq_nonneg _)
  exact h.variance hp hz hd hx hx'

end Patterns.Weighted.AxisPressure
