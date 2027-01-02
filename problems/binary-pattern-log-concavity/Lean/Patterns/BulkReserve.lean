import Patterns.BulkBalance

/-!
# Charging for the depth of a dip

If (1+d)H ≤ 1, we can add 8d to the left side of the budget.
The estimate uses the full square of the mean and holds for
every d ≥ 0, without a stationarity condition.
-/

noncomputable section
namespace Patterns.Density.Barrier

def Reserve (y a s d : ℝ) : Prop :=
  8 + 2/a + 2*a + a^2/y + 2*a/y^2 + (4 + 2*y/a + 2*a/y)*s + 8*d < y + 4/y

variable {y a s d : ℝ} {p : ℕ} {x z e : ℝ}

theorem Reserve.budget (hr : Reserve y a s d) (hd : 0 ≤ d) : Budget y a s := by
  unfold Reserve at hr
  unfold Budget
  linarith only [hr,hd]

theorem mean_square (hp : 0 < p) (hx : 0 < x) (h : x < 1) (he : 0 < e) (he' : e < 1) :
    (1+e)^2*(1-e)*p*(1+mean p x) ≤ slope p x e^2 := by
  let M := 1+mean p x
  have hm : 0 < M := by unfold M; linarith [mean_nonneg hp hx h]
  have hu := sub_pos.mpr he'
  have hi : 0 < geom (x^p) := geom_pos (pow_pos hx _) (pow_lt_one₀ hx.le h hp.ne')
  have hl : (1+e)*M + (1-e)*p/2 ≤ slope p x e := by
    unfold M slope mean cost
    linarith only [show 0 ≤ (p:ℝ)*geom (x^p) by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hl 2
  change (1+e)^2*(1-e)*p*M ≤ _
  linarith only [ht,sq_nonneg ((1+e)*M - (1-e)*p/2),
    show 0 ≤ (1+e)*(1-e)^2*p*M by positivity]

private lemma rescale {N M : ℝ} (hp : 0 < N) (hm : 0 < M) (he : 0 < e) (he' : e < 1)
    (hd : excess N M e + d*((1+e)^2*(1-e)*N*M) < 0) :
    Reserve (N/M) (tilt (N/M) e) (1/N) d := by
  have hu := sub_pos.mpr he'
  have hk : 0 < (1+e)^2*(1-e)*N*M/8 := by positivity
  unfold Reserve
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [← sub_neg, ← mul_sub]
  convert hd using 1
  unfold tilt excess
  field_simp
  ring

theorem reserve (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : 0 ≤ d) (hl : (1+d)*profile p x z ≤ 1) :
    Reserve (scale p x) (tilt (scale p x) (share p x z)) (1/p) d := by
  have := mean_nonneg hp hx h
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  refine rescale (by positivity) (by positivity) he he' ?_
  have hg := geom_pos (pow_pos hx p) (pow_lt_one₀ hx.le h hp.ne')
  have hr : 0 < (p+1+share p x z) * p * geom (x^p) := by positivity
  rw [profile,← mul_div_assoc,div_le_one (spread_pos hp hx h he he')] at hl
  linarith only [hl,hr,balance p x (share p x z),
    mul_le_mul_of_nonneg_left (mean_square hp hx h he he') hd]

end Patterns.Density.Barrier
