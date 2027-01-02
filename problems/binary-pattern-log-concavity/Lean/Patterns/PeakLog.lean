import Patterns.PeakPrice

/-!
# A quadratic lower support in the radius

Using the log tangent at the square root of x/r gains a uniform
square. The affine tangent alone loses the comparison at p = 56.
-/

noncomputable section
namespace Patterns.Density.Peak
open Real Barrier

variable {p : ℕ} {x r y a A B : ℝ}

private lemma log_tangent (hx : 0 < x) : 1-x ≤ -log x := by
  have ht := add_one_le_exp (log x)
  rw [exp_log hx] at ht
  linarith only [ht]

theorem radius_support (hx : 0 < x) (h : x < 1) (hr : 0 < r) (hr' : r < 1) :
    1-x/r+(x-r)^2/4 ≤ -log x + log r := by
  let c := √(x/r)
  have hc : 0 < c := by unfold c; positivity
  have hh : c^2 = x/r := sq_sqrt (by positivity)
  have hi := (eq_div_iff hr.ne').mp hh
  have hl : 2*log c = log x-log r := by
    rw [← log_div hx.ne' hr.ne',← hh,log_pow,Nat.cast_ofNat]
  have hu : r*c ≤ 1 := by
    have hb : (r*c)^2 = r*x := by linarith only [congrArg (fun v => r*v) hi]
    nlinarith only [hb,show r*x ≤ 1 from (mul_le_of_le_one_left hx.le hr'.le).trans h.le]
  have hd : x-r = (c-1)*(r*c+r) := by linarith only [hi]
  have hs : (x-r)^2 ≤ (c-1)^2*2^2 := by
    rw [hd,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : r*c+r ≤ 2) 2) (sq_nonneg _)
  linarith only [log_tangent hc,hl,hs,hh]

def lift (N A d : ℝ) := (N-2)*(d/(N-A)+d^2/(4*N^2))
def angle (A B y a : ℝ) := 1-B/a + (1-y/A) + 2*(1-(y-a)/(A-B))

theorem shifted (hp : 37 ≤ p) (hx : 0 < x) (h : x < 1) (hr : 0 < r) (hr' : r < 1)
    (hy : y = radius p x) (hA : A = radius p r) :
    lift p A (y-A) ≤ ((p:ℝ)-2)*(-log x) - ((p:ℝ)-2)*(-log r) := by
  have hi : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hp' : 0 < p := by omega
  have he : (y-A)/((p:ℝ)-A)+(y-A)^2/(4*(p:ℝ)^2) = 1-x/r+(x-r)^2/4 := by
    rw [hy,hA,radius,radius,show (p:ℝ)-p*(1-r) = p*r by ring]
    field_simp
    ring
  unfold lift
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (radius_support hx h hr hr') (sub_nonneg.mpr hi)]

private theorem ratio (hx : 0 < x) (hr : 0 < r) :
    1-r/x ≤ log x-log r := by
  have hh := log_tangent (div_pos hr hx)
  rw [log_div hr.ne' hx.ne'] at hh
  linarith only [hh]

theorem angle_le (ha : 0 < a) (hy : a < y) (hB : 0 < B) (hA : B < A) :
    angle A B y a ≤ log (factor y a) - log (factor A B) := by
  have hi := ha.trans hy
  have hj := hB.trans hA
  have hs := sub_pos.mpr hy
  have ht := sub_pos.mpr hA
  unfold factor angle
  rw [log_div ha.ne' (by positivity),log_div hB.ne' (by positivity),
    log_mul hi.ne' (by positivity),log_mul hj.ne' (by positivity),log_pow,log_pow,
    Nat.cast_ofNat]
  linarith only [ratio ha hB,ratio hj hi,ratio ht hs]

theorem omitted_le {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.000003) :
    -(2.00001*q) ≤ log ((1-q)^2) := by
  have h : 0 < 1-q := by linarith
  have hh := ratio h zero_lt_one
  rw [log_one] at hh
  rw [log_pow,Nat.cast_ofNat]
  have hb : 1/(1-q) ≤ 1+1.000005*q := by
    rw [div_le_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_left hu hq,hq]
  linarith only [hh,hb]

end Patterns.Density.Peak
