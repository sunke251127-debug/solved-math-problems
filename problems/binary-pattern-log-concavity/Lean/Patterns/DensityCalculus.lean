import Patterns.DensityRoot

/-! Two logarithmic derivatives recover the slope and the spread appearing
in the density classification. -/

noncomputable section
namespace Patterns.Density

def euler (f : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv f x
def pressure (p : ℕ) (z x : ℝ) : ℝ := Real.log (base p z x)
def curvature (p : ℕ) (z x : ℝ) : ℝ :=
  euler (pressure p z) x ^ 2 / euler (euler (pressure p z)) x

variable {p : ℕ} {x z : ℝ}

theorem root_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    HasDerivAt (root p z)
      (((p:ℝ)/2+(mean p x - cost p)*share p x z) * root p z x / x) x := by
  have hg : 0 < gap p z x := gap_pos hx hz
  have ht := ((words_deriv hp hx h).add (gap_deriv hp hx h hz)).div_const 2
  convert ht using 1
  rw [show share p x z = words p x/gap p z x from rfl]
  unfold cost root
  field_simp
  ring

theorem base_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    HasDerivAt (base p z) (slope p x (share p x z)*base p z x/x) x := by
  have ht := (geom_deriv hx h).mul (root_deriv hp hx h hz)
  convert ht using 1
  unfold base slope cost
  ring

theorem slope_eq (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    euler (pressure p z) x = slope p x (share p x z) := by
  have hb := base_pos hp hx h hz
  have ht := ((base_deriv hp hx h hz).log hb.ne').deriv
  unfold euler pressure
  rw [ht]
  field_simp

theorem slope_deriv (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    HasDerivAt (fun t => slope p t (share p t z))
      (spread p x (share p x z)/x) x := by
  have he := share_deriv hp hx h hz
  have ht := (((geom_deriv hx h).const_add 2).add
    (((hasDerivAt_const x (1:ℝ)).sub he).mul_const (cost p))).add
      (he.mul (mean_deriv hp hx h))
  convert ht using 1
  unfold spread variance
  ring

theorem spread_eq (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    euler (euler (pressure p z)) x = spread p x (share p x z) := by
  have ht := slope_deriv hp hx h hz
  have hg : HasDerivAt (euler (pressure p z)) (spread p x (share p x z)/x) x := by
    apply ht.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx h] with y hy
    exact slope_eq hp hy.1 hy.2 hz
  unfold euler at *
  rw [hg.deriv]
  field_simp

theorem curvature_eq (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z) :
    curvature p z x = profile p x z := by
  unfold curvature profile
  rw [spread_eq hp hx h hz, slope_eq hp hx h hz]

theorem curvature_iff (hp : 0 < p) :
    (∀ z x : ℝ, 0 < z → 0 < x → x < 1 → 1 < curvature p z x) ↔ p + 2 ≤ 15 := by
  rw [← profile_iff hp]
  constructor
  · intro hh x z hx h hz
    rw [← curvature_eq hp hx h hz]
    exact hh z x hz hx h
  · intro hh z x hz hx h
    rw [curvature_eq hp hx h hz]
    exact hh x z hx h hz

end Patterns.Density
