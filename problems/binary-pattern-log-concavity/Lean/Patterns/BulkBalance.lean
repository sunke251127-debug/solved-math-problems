import Patterns.DensityLength

/-!
# An exact cost for the condition H ≤ 1

Use M = 1 + mean, instead of the untruncated geometric mean.
All the terms involving the omitted tail combine into one
nonnegative multiple of p x^p / (1 - x^p).
-/

noncomputable section
namespace Patterns.Density.Barrier

def excess (p M e : ℝ) : ℝ :=
  (1+e)*e^2*M^2 + (1+e)*(1+p*(1-e^2))*M - (1-e)*(e^2+2*e-1)*p^2/4

def scale (p : ℕ) (x : ℝ) := (p:ℝ) / (1 + mean p x)
def tilt (y e : ℝ) := y * (1-e)/(1+e)

variable {p : ℕ} {x z y e : ℝ}

theorem balance (p : ℕ) (x e : ℝ) :
    slope p x e ^ 2 - spread p x e =
      excess p (1 + mean p x) e + (p + 1 + e) * p * geom (x^p) := by
  unfold excess slope spread cost variance mean
  ring

theorem below (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) : excess p (1 + mean p x) (share p x z) < 0 := by
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  have hg := geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le h hp.ne')
  have ht := (div_le_one (spread_pos hp hx h he he')).mp hd
  have hr : 0 < (p+1+share p x z) * p * geom (x^p) := by positivity
  linarith only [hr,ht,balance p x (share p x z)]

theorem scale_ge (hp : 0 < p) (hx : 0 < x) (h : x < 1) : 1 ≤ scale p x := by
  have := mean_nonneg hp hx h
  rw [scale, one_le_div (by positivity)]
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  linarith [mean_midpoint hp hx h]

theorem tilt_range (hy : 0 < y) (he : 0 < e) (he' : e < 1) :
    0 < tilt y e ∧ tilt y e < y := by
  unfold tilt
  exact ⟨by have := sub_pos.mpr he'; positivity,
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

/-- A necessary condition in three positive dimensionless variables.
Here s = 1/p and a = y (1-e)/(1+e). -/
def Budget (y a s : ℝ) : Prop :=
  8 + 2/a + 2*a + a^2/y + 2*a/y^2 + (4 + 2*y/a + 2*a/y)*s < y + 4/y

end Patterns.Density.Barrier
