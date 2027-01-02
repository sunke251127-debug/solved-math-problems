import Patterns.AxisFlowAngleUniform

/-!
# The share controls the smallest width

The identity relating share and radius gives two
different estimates. A lower bound for the weight
makes the share small. An upper bound keeps the
geometric variance below a fraction of the share.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

theorem angle_unit_share (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 1 < z) (ht : z ≤ 1187800) :
    Density.share 1 x z ≤ 1/1000 ∧ x ≤ Density.share 1 x z/10 := by
  have hh : x < 1 := by linarith only [hu]
  have hw := zero_lt_one.trans hz
  have he := (Density.share_bounds (by decide : 0 < 1) hx hh hw).1
  have hi := share_one_identity hx hh hw
  constructor
  · by_contra! hy
    have hn := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1000) hy.le 2
    linarith only [hn,hi,hu,mul_le_mul_of_nonneg_right
      (show 4 ≤ x+4*z by linarith only [hx,hz]) (sq_nonneg (Density.share 1 x z))]
  apply le_of_sq_le_sq _ (by positivity)
  have ha : x ≤ 5000000*Density.share 1 x z^2 := by
    linarith only [hi,mul_le_mul_of_nonneg_right
      (show x+4*z ≤ 5000000 by linarith only [hu,ht]) (sq_nonneg (Density.share 1 x z))]
  linarith only [mul_le_mul_of_nonneg_right hu hx.le,ha,sq_nonneg (Density.share 1 x z)]

theorem angle_unit_spread (hx : 0 < x) (hu : x ≤ 1/1000000000)
    (hz : 1 < z) (ht : z ≤ 1187800) :
    Density.spread 1 x (Density.share 1 x z) ≤ Density.share 1 x z ∧
    Density.spread 1 x (Density.share 1 x z) ≤ 1/100 := by
  have hh : x < 1 := by linarith only [hu]
  have hw := zero_lt_one.trans hz
  have he := (Density.share_bounds (by decide : 0 < 1) hx hh hw).1
  obtain ⟨hl,hr⟩ := angle_unit_share hx hu hz ht
  have hd : saddleLoss 1 x = -(1/2) := by
    simp only [saddleLoss,Density.cost,Density.mean,pow_one,Nat.cast_one]
    ring
  have ha := angle_spread (by decide : 0 < 1) hx hh hw
  rw [angleExtra,hd] at ha
  have hg := (angle_geo_range hx (by linarith only [hu])).2.1
  constructor <;> linarith only [ha,hg,he,hl,hr,pow_nonneg he.le 3]

end Patterns.Weighted.AxisFlow
