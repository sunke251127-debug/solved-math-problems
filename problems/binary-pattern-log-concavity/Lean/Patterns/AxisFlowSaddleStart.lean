import Patterns.AxisPressureRadius

/-!
# The speed close to radius zero

The ordinary step has weight at least x. This
gives an explicit linear majorant for the fraction
of sites covered by dimers, for every p at least three.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density Set

variable {P K p n k r s a b i j : ℕ} {x y z w v d t e q u g l : ℝ}

theorem monomer_floor (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) :
    x ≤ Density.words p x := by
  have hh := pow_le_pow_of_le_one hx.le hu.le hp
  rw [pow_one] at hh
  rw [Density.words,le_div_iff₀ (sub_pos.mpr hu)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) hx.le

theorem saddle_mark (hp : 3 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    1-Density.share p x z ≤ 4*z*x := by
  have ha := monomer_floor (by omega : 1 ≤ p) hx hu
  have ht := (Density.share_bounds (by omega : 0 < p) hx hu hz).2
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  have he : Density.gap p z x ^ 2 = Density.words p x^2+4*z*x^p := Real.sq_sqrt (by positivity)
  have hw : 1-Density.share p x z ≤ 1-(Density.share p x z)^2 := by
    linarith only [mul_nonneg (Density.share_bounds (by omega : 0 < p) hx hu hz).1.le (sub_nonneg.mpr ht.le)]
  refine hw.trans ?_
  change 1-(Density.words p x/Density.gap p z x)^2 ≤ _
  rw [div_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hg 2)
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_pos hg _).ne']
  have h₁ : x^2 ≤ Density.gap p z x^2 := by
    linarith only [he,pow_le_pow_left₀ hx.le ha 2,show 0 ≤ 4*z*x^p by positivity]
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*z*x),
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hu.le hp) (by positivity : 0 ≤ 4*z)]

theorem saddle_start (hp : 3 ≤ p) (hx : 0 < x) (hu : x ≤ 1/2) (hz : 0 < z) :
    AxisPressure.speed p z x ≤ 2+(4+2*z*p)*x := by
  have h : x < 1 := by linarith
  have hn : 0 < p := by omega
  have hg : Density.geom x ≤ 2*x := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr h)]
    nlinarith only [hu,hx]
  have he := (Density.share_bounds hn hx h hz).2
  have hl := mul_le_mul_of_nonneg_left (saddle_mark hp hx h hz) (Nat.cast_nonneg (α:=ℝ) p)
  have ht := mul_le_mul_of_nonneg_right he.le (Density.mean_nonneg hn hx h)
  unfold AxisPressure.speed Density.slope Density.cost
  linarith only [hg,hl,ht,he,Density.mean_le_geom hn hx h]

end Patterns.Weighted.AxisFlow
