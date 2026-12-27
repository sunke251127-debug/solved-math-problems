import Patterns.AxisFlowOuterLarge

/-!
# An elementary test for a geometric tail

A block of n pairs of free steps pays for
one factor of one plus n times the squared
attenuation cost. Unused factors are discarded.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Filter MeasureTheory

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z : ℂ} {f : ℝ → ℝ} {F : ℝ → ℂ}

open scoped Real

def OuterSmall (k : ℕ) (y : ℝ) : Prop :=
  10^12*76*((k:ℝ)+3)^5*y^(k-3) ≤ 1

theorem outer_block (hy : 0 ≤ y) (hu : y ≤ 1) (ha : 0 ≤ x)
    (hh : y^2*(1+x) ≤ 1) (hn : 2*n*j ≤ k-3)
    (hg : 10^12*76*((k:ℝ)+3)^5 ≤ (1+n*x)^j) :
    OuterSmall k y := by
  have hb := one_add_mul_le_pow (by linarith only [ha] : -2 ≤ x) n
  have hs := pow_le_one₀ (by positivity) hh (n:=n)
  rw [mul_pow] at hs
  have hm := (mul_le_mul_of_nonneg_left hb (show 0 ≤ (y^2)^n by positivity)).trans hs
  have ht := pow_le_one₀ (by positivity) hm (n:=j)
  rw [mul_pow,← pow_mul y 2 n,← pow_mul y (2*n) j,mul_comm (y^(2*n*j)) _] at ht
  exact (mul_le_mul hg (pow_le_pow_of_le_one hy hu hn) (by positivity)
    (by positivity)).trans ht

theorem outer_magnitude (hw : 5000000 ≤ w) (hq : 0 < q) (hh : q^2 ≤ 512*w)
    (hn : w ≤ 402*(n:ℝ)) : w ≤ 6000000*((n:ℝ)*((39/10)/q))^2 := by
  have hp : 0 < w := by linarith only [hw]
  apply le_of_mul_le_mul_right _ (pow_pos hq 2)
  rw [mul_assoc 6000000,← mul_pow,mul_assoc (n:ℝ),div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,pow_le_pow_left₀ hp.le hn 2,
    sq_nonneg (n:ℝ)]

theorem outer_magnitude_power (hw : 5000000 ≤ w) (hy : 0 ≤ y)
    (hh : w ≤ 6000000*y^2) :
    10^12*76*w^5 ≤ (1+y)^200 := by
  have hp : 0 < w := by linarith only [hw]
  have he : 19/10 ≤ 1+y := by
    have ht : 9/10 ≤ y := le_of_sq_le_sq (by linarith only [hh,hw]) hy
    linarith only [ht]
  have hj : 10^12*76*6000000^5 ≤ (1+y)^190 :=
    (by norm_num : (10:ℝ)^12*76*6000000^5 ≤ (19/10)^190).trans
      (pow_le_pow_left₀ (by norm_num) he _)
  have hk : y^10 ≤ (1+y)^10 := pow_le_pow_left₀ hy (le_add_of_nonneg_left zero_le_one) _
  rw [show (200:ℕ)=190+10 by decide,pow_add]
  apply le_trans _ (mul_le_mul hj hk (by positivity) (by positivity))
  linarith only [pow_le_pow_left₀ hp.le hh 5]

end Patterns.Weighted.AxisFlow
