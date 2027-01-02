import Patterns.AxisFlowSaddleWord

/-!
# A strictly positive displacement difference

A dimer uses p letters and an ordinary tile uses
one plus its geometric excess. On short rows the
difference per site stays away from zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density Set

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

def saddleLoss (p : ℕ) (x : ℝ) := Density.cost p-Density.mean p x

def fixedSpread (p : ℕ) (x e : ℝ) :=
  Density.geom x*(1+Density.geom x) + e*Density.variance p x

def slopeMove (p : ℕ) (x e : ℝ) :=
  fixedSpread p x e/(2*saddleLoss p x)

theorem saddle_speed (p : ℕ) (x e : ℝ) :
    Density.slope p x e = (p:ℝ)/2+1+Density.geom x-e*saddleLoss p x := by
  unfold Density.slope saddleLoss Density.cost
  ring

theorem saddle_spread (p : ℕ) (x e : ℝ) :
    Density.spread p x e = fixedSpread p x e+e*(1-e^2)*saddleLoss p x^2 := rfl

theorem saddle_product (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) (e : ℝ) :
    (p:ℝ)-Density.slope p x e ≤ (1+e)*saddleLoss p x := by
  rw [saddle_speed]
  unfold saddleLoss Density.cost
  linarith only [Density.mean_le_geom hp hx hu]

theorem saddle_loss (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (h : AxisPressure.speed p z x ≤ 19/25*p) :
    3/25*(p:ℝ) ≤ saddleLoss p x := by
  have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨he,he'⟩ := Density.share_bounds hp hx hu hz
  have hh := saddle_product hp hx hu (Density.share p x z)
  unfold AxisPressure.speed at h
  apply le_of_mul_le_mul_left _ (show 0 < 1+Density.share p x z by positivity)
  linarith only [hh,h,mul_le_mul_of_nonneg_right he'.le ht.le]

theorem fixed_spread_pos (hp : 1 ≤ p) (hx : 0 < x) (hu : x < 1) (he : 0 < e) :
    0 < fixedSpread p x e := by
  have hg := Density.geom_pos hx hu
  have hv := Density.variance_nonneg hp hx hu
  unfold fixedSpread
  positivity

theorem SaddleAt.loss (h : SaddleAt c z x) (hn : Below c) (hz : 0 < z)
    (hp : 55 ≤ c.p) (hk : 2 ≤ c.k) : 0 < saddleLoss c.p x := by
  have ht : 0 < (c.p:ℝ) := Nat.cast_pos.mpr c.hp
  exact lt_of_lt_of_le (by positivity) (saddle_loss c.hp h.1.1 h.1.2 hz (h.short hn hp hk))

end Patterns.Weighted.AxisFlow
