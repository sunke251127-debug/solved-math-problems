import Patterns.PeakDepth

/-!
# The truncated gap in elementary coordinates

Keeping the first power of the omitted geometric tail is essential
for distinguishing 55 from 56. Both coefficients are nonnegative
in the region needed for that comparison.
-/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

def baseGap (s y a : ℝ) :=
  8+2/a+2*a+a^2/y+2*a/y^2+(4+2*y/a+2*a/y)*s-y-4/y

def tailGap (y a : ℝ) :=
  (y-2)^2/a+(a-2)^2/y-4/a-4/y-5*y+8+3*a

variable {p : ℕ} {N x y a e z : ℝ}

theorem tail_nonneg (hy : 12 ≤ y) (ha : 0 < a) (hu : a ≤ 2) :
    0 ≤ tailGap y a := by
  have hi : 0 < y := by linarith
  have ht : 0 ≤ y^2-4*y*a-a^2-4*y+4*a := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 4*y-4 by linarith),
      mul_nonneg (show 0 ≤ y-12 by linarith) hi.le,pow_le_pow_left₀ ha.le hu 2]
  unfold tailGap
  field_simp
  linarith only [mul_nonneg (show 0 ≤ y-a by linarith) ht]

set_option maxHeartbeats 800000 in
private lemma rescale (hN : 0 < N) (hy : 0 < y) (he : 0 < e) (he' : e < 1)
    (ha : a = tilt y e) (R : ℝ) :
    excess N (N/y - N*R) e + (N+1+e)*N*R =
      (1+e)^2*(1-e)*N^2/(8*y) *
        (baseGap (1/N) y a + R*tailGap y a + 2*R^2*(y-a)^2/a) := by
  have hf : 0 < a := by rw [ha]; exact (tilt_range hy he he').1
  unfold baseGap tailGap excess
  field_simp
  rw [ha,tilt]
  field_simp
  ring

theorem scaled_gap {d : ℝ} (hp : 0 < p) (hp' : p ≤ 74) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : 0 ≤ d) (hl : (1+d)*profile p x z ≤ 1) (hq : x^p ≤ 0.000003)
    (hy : y = radius p x) (hy' : 12 ≤ y)
    (ha : a = tilt y (share p x z)) (hu : a ≤ 2) :
    baseGap (1/p) y a + x^p*tailGap y a + 7*d ≤ 0 := by
  have hi : 0 < y := by linarith
  obtain ⟨he,he'⟩ := share_bounds hp hx h hz
  have hf : 0 < a := by rw [ha]; exact (tilt_range hi he he').1
  have ht := sub_pos.mpr h
  have hm : 1+mean p x = (p:ℝ)/y - p*geom (x^p) := by
    have hh : 1+geom x = (p:ℝ)/y := by
      rw [hy,radius,geom]
      field_simp
      ring
    unfold mean
    linarith only [hh]
  have hi' := slope_charge hp hp' hx h hy hi he he' hq hm
  rw [profile,← mul_div_assoc,div_le_one (spread_pos hp hx h he he')] at hl
  have hh := balance p x (share p x z)
  rw [hm,rescale (Nat.cast_pos.mpr hp) hi he he' ha] at hh
  have ht' := sub_pos.mpr he'
  have hb : baseGap (1/p) y a + geom (x^p)*tailGap y a +
      2*geom (x^p)^2*(y-a)^2/a + 7*d ≤ 0 := by
    apply le_of_mul_le_mul_left _
      (show 0 < (1+share p x z)^2*(1-share p x z)*(p:ℝ)^2/(8*y) by positivity)
    linarith only [hh,hl,mul_le_mul_of_nonneg_right hi' hd]
  have hr : x^p ≤ geom (x^p) := by
    rw [geom,le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hx.le h hp.ne'))]
    linarith only [sq_nonneg (x^p)]
  linarith only [hb,mul_le_mul_of_nonneg_right hr (tail_nonneg hy' hf hu),
    show 0 ≤ 2*geom (x^p)^2*(y-a)^2/a by positivity]

end Patterns.Density.Peak
