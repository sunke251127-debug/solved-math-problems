import Patterns.DensityLength
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Logarithmic differentiation for the length matrix. -/

noncomputable section
namespace Patterns.Density

variable {p : ℕ} {x z : ℝ}

theorem pow_deriv (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y^p) ((p:ℝ)*x^p/x) x := by
  have ht := (hasDerivAt_id' x).pow p
  have he : (p:ℝ)*x^p/x = (p:ℝ)*x^(p-1)*1 := by
    rw [← Nat.sub_add_cancel hp, pow_succ x (p-1)]
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [he]
  exact ht

theorem geom_deriv (hx : 0 < x) (h : x < 1) :
    HasDerivAt geom (geom x * (1+geom x)/x) x := by
  have hi := hasDerivAt_id' x
  have hc := hasDerivAt_const x (1:ℝ)
  have hd := sub_pos.mpr h
  have ht := hi.div (hc.sub hi) hd.ne'
  unfold geom
  convert ht using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem mean_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    HasDerivAt (mean p) (variance p x / x) x := by
  have hr := (geom_deriv (pow_pos hx p) (pow_lt_one₀ hx.le h hp.ne')).comp x (pow_deriv hp hx)
  have ht := (geom_deriv hx h).sub (hr.const_mul (p:ℝ))
  unfold variance
  convert ht using 1
  field_simp

theorem words_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) :
    HasDerivAt (words p) ((1+mean p x)*words p x/x) x := by
  have hi := hasDerivAt_id' x
  have hc := hasDerivAt_const x (1:ℝ)
  have hd := sub_pos.mpr h
  have he := sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne')
  have ht := (hi.mul (hc.sub (pow_deriv hp hx))).div (hc.sub hi) hd.ne'
  unfold mean geom words
  convert ht using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

end Patterns.Density
