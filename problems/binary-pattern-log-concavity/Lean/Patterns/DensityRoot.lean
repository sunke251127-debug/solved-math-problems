import Patterns.DensityDerivative

/-! The characteristic equation and its positive root. -/

noncomputable section
namespace Patterns.Density

def gap (p : ℕ) (z x : ℝ) : ℝ := Real.sqrt (words p x ^ 2 + 4*z*x^p)
def root (p : ℕ) (z x : ℝ) : ℝ := (words p x + gap p z x)/2
def base (p : ℕ) (z x : ℝ) : ℝ := geom x * root p z x

variable {p : ℕ} {x z : ℝ}

theorem gap_pos (hx : 0 < x) (hz : 0 < z) : 0 < gap p z x := by
  unfold gap
  positivity

theorem characteristic (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    root p z x ^ 2 = words p x * root p z x + z*x^p := by
  have ht : gap p z x ^ 2 = words p x ^ 2 + 4*z*x^p :=
    Real.sq_sqrt (by positivity)
  unfold root
  linarith

theorem base_pos (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    0 < base p z x := by
  have := words_pos hp hx h
  unfold base root
  exact mul_pos (geom_pos hx h) (div_pos (add_pos this (gap_pos hx hz)) (by norm_num))

private lemma gap_sq (p : ℕ) (hx : 0 < x) (hz : 0 < z) :
    4*z*x^p = gap p z x ^ 2 - words p x ^ 2 := by
  unfold gap
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem gap_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    HasDerivAt (gap p z)
      (((p:ℝ)/2+(mean p x - cost p)*share p x z ^ 2) * gap p z x / x) x := by
  have ht := (((words_deriv hp hx h).pow 2).add
    ((pow_deriv hp hx).const_mul (4*z))).sqrt
      (show words p x ^ 2 + 4*z*x^p ≠ 0 by positivity)
  have hg : 0 < gap p z x := gap_pos hx hz
  change HasDerivAt (gap p z) ((_ + _) / (2 * gap p z x)) x at ht
  change HasDerivAt _ (((p:ℝ)/2+(mean p x - cost p)*(words p x / gap p z x)^2)
    * gap p z x / x) _
  convert ht using 1
  unfold cost
  push_cast
  field_simp
  linarith [congrArg (fun a => (p:ℝ)*a) (gap_sq p hx hz)]

theorem share_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    HasDerivAt (fun t => share p t z)
      ((mean p x - cost p)*share p x z*(1-share p x z^2)/x) x := by
  have hg : 0 < gap p z x := gap_pos hx hz
  have ht := (words_deriv hp hx h).div (gap_deriv hp hx h hz) hg.ne'
  convert ht using 1
  rw [show share p x z = words p x/gap p z x from rfl]
  unfold cost
  field_simp
  ring

end Patterns.Density
