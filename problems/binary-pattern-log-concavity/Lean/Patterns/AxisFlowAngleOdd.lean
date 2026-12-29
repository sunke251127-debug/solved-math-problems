import Patterns.AxisFlowAngleCut

/-!
# The two exceptional small widths

At widths one and three, the shortest pair and a
dimer differ by exactly one unit of length. Their
mismatch controls the variance missed by the free
geometric factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p k n j r s i : ℕ} {c : Center} {x y z a b d e t u v w g l R L M N Q : ℝ}
  {X Y Z S T U V F D G A B H J W : ℂ}

open scoped Real ComplexConjugate

def angleExtra (p : ℕ) (x e : ℝ) := e*(1-e^2)*saddleLoss p x^2

theorem angle_odd_cost (hp : p=1 ∨ p=3) (ht : |t| ≤ π) : t^2/5 ≤ angleCost p t := by
  have he : ((p:ℝ)-2)*t = -t ∨ ((p:ℝ)-2)*t = t := by
    rcases hp with h|h
    · left
      rw [h,Nat.cast_one]
      ring
    right
    rw [h,Nat.cast_ofNat]
    ring
  unfold angleCost
  rcases he with h|h
  · rw [h,Real.cos_neg]
    exact angle_cos ht
  rw [h]
  exact angle_cos ht

theorem angle_odd_loss (hp : p=1 ∨ p=3) (hx : 0 < x) (hu : x ≤ 1/100) :
    saddleLoss p x^2 ≤ 1/4 := by
  have hh : x < 1 := by linarith only [hu]
  rcases hp with h|h
  · rw [h]
    simp only [saddleLoss,Density.cost,Density.mean,pow_one,Nat.cast_one]
    exact le_of_eq (by ring)
  rw [h]
  have hg : Density.geom x ≤ 1 := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr hh)]
    linarith only [hu]
  have he := Density.mean_nonneg (by decide : 0 < 3) hx hh
  have hm := (Density.mean_le_geom (by decide : 0 < 3) hx hh).trans hg
  rw [saddleLoss,Density.cost,Nat.cast_ofNat]
  linarith only [mul_nonneg he (sub_nonneg.mpr hm)]

theorem angle_odd (hp : p=1 ∨ p=3) (hx : 0 < x) (hu : x ≤ 1/100)
    (he : 0 < e) (hf : e < 1) (ht : |t| ≤ π) :
    9/100*(angleExtra p x e*t^2) ≤ angleLoss p x e t := by
  have hw := sub_nonneg.mpr hf.le
  have h₀ := mul_nonneg he.le hw
  have h₁ : e*(1-e^2) ≤ 2*(e*(1-e)) := by
    linarith only [mul_nonneg he.le (sq_nonneg (1-e))]
  have h₂ := mul_le_mul h₁ (angle_odd_loss hp hx hu) (sq_nonneg _)
    (by positivity)
  have hc : (99/100:ℝ)^2 ≤ (1-x)^2 := pow_le_pow_left₀ (by norm_num)
    (by linarith only [hu]) 2
  have hd := mul_le_mul hc (angle_odd_cost hp ht) (by positivity) (sq_nonneg _)
  unfold angleExtra angleLoss
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg t),
    mul_le_mul_of_nonneg_left hd h₀,mul_nonneg h₀ (sq_nonneg t)]

end Patterns.Weighted.AxisFlow
