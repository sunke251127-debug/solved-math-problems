import Patterns.PeakPrice

/-!
# The cost of depth on the finite band

For a dip to level 1/(1+d), the radius variable is at least 12+8d.
In the untruncated coordinates we can retain a term of size 7d.
-/

noncomputable section
namespace Patterns.Density.Peak
open Barrier

variable {p : ℕ} {x z d y a s e : ℝ}

private lemma boost (hr : Reserve y a s d) (hy : 12 ≤ y) (ha : 0 < a)
    (hs : 0 < s) (hu : s ≤ 1/37) (hl : 1/74 ≤ s) :
    12+8*d+1/450 ≤ y := by
  have h : 0 < y := by linarith
  have h1 : 4/y ≤ 0.344 := (div_le_iff₀ h).mpr (by linarith)
  have h2 : 4+22*s ≤ 2/a+2*a+2*y/a*s := by
    have hb : 11+(11/2)^2*s ≤ y := by linarith
    field_simp
    linarith only [sq_nonneg (a-1-11/2*s),mul_le_mul_of_nonneg_right hb hs.le]
  unfold Reserve at hr
  linarith only [h1,h2,hr,hl,show 0 ≤ a^2/y+2*a/y^2+2*a/y*s by positivity]

theorem radius_depth (hp : 37 ≤ p) (hp' : p ≤ 74) (hx : 0 < x) (h : x < 1)
    (hz : 0 < z) (hd : 0 ≤ d) (hl : (1+d)*profile p x z ≤ 1) :
    12+8*d ≤ radius p x := by
  have hi : 0 < p := by omega
  have hh : profile p x z ≤ 1 := by
    by_contra! hn
    linarith only [hl,hn,mul_nonneg hd (zero_le_one.trans hn.le)]
  have hr := reserve hi hx h hz hd hl
  have hu : 1/(p:ℝ) ≤ 1/37 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hs : 1/(74:ℝ) ≤ 1/p :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp')
  have he := share_bounds hi hx h hz
  have hy := scale_lower hi hx h hz hh
  have ha := (tilt_range (by linarith : 0 < scale p x) he.1 he.2).1
  linarith only [(close hi hx h hz hh).1,
    boost hr (by linarith) ha (by positivity) hu hs]

theorem slope_charge (hp : 0 < p) (hp' : p ≤ 74) (hx : 0 < x) (h : x < 1)
    (hy : y = radius p x) (hy' : 0 < y) (he : 0 < e) (he' : e < 1)
    (hq : x^p ≤ 0.000003) (hm : 1+mean p x = (p:ℝ)/y-p*geom (x^p)) :
    (1+e)^2*(1-e)*(p:ℝ)^2/(8*y)*7 ≤ slope p x e^2 := by
  have hi : (p:ℝ) ≤ 74 := by exact_mod_cast hp'
  have hu : geom (x^p) ≤ 0.00001 := by
    rw [geom,div_le_iff₀ (by linarith : 0 < 1-x^p)]
    linarith only [hq]
  have hb : y ≤ 74 := by
    rw [hy,radius]
    linarith only [hi,mul_pos (Nat.cast_pos.mpr hp) hx]
  have ht : (p:ℝ)*7/(8*y) ≤ 1+mean p x := by
    have h0 : 7/(8*y) ≤ 1/y-geom (x^p) := by
      field_simp
      linarith only [hb,mul_le_mul_of_nonneg_right hu hy'.le]
    rw [hm]
    convert mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg p) using 1 <;> ring
  apply le_trans _ (mean_square hp hx h he he')
  have hn := sub_pos.mpr he'
  convert mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (1+e)^2*(1-e)*p by positivity) using 1
  ring

end Patterns.Density.Peak
