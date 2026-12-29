import Patterns.AxisFlowEdgeMean

/-!
# A speed bound in terms of the spread

At width two the ordinary contribution is enough.
At larger widths the same estimate holds as soon
as the spread falls below the stated threshold.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem narrow_speed (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (ht : z ≤ 1187800) (hv : Density.spread p x (Density.share p x z) ≤ 1/50000) :
    AxisPressure.speed p z x ≤ 2+2*Density.spread p x (Density.share p x z) := by
  have hn : 0 < p := by omega
  obtain ⟨he,hf⟩ := Density.share_bounds hn hx hu hz
  have hg := Density.geom_pos hx hu
  have hm := Density.mean_le_geom hn hx hu
  have hl := spread_split hn hx hu he.le
  have hh : 0 ≤ 1-Density.share p x z^2 := sub_nonneg.mpr (pow_le_one₀ he.le hf.le)
  have hs := (le_add_of_nonneg_right (mul_nonneg (mul_nonneg he.le hh)
    (sq_nonneg (saddleLoss p x)))).trans hl
  by_cases hw : p=2
  · have hc : Density.cost p = 0 := by norm_num [hw,Density.cost]
    have hb := mul_le_of_le_one_left (Density.mean_nonneg hn hx hu) hf.le
    rw [AxisPressure.speed,Density.slope,hc]
    linarith only [hm,hs,hb]
  have hd : 2/5 ≤ saddleLoss p x := by
    have h₁ : (3:ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    unfold saddleLoss Density.cost
    linarith only [hm,hs,hv,h₁]
  have ha := narrow_scalar hg.le hd (compact_share hp hx hu hz ht) hf.le (hl.trans hv)
  have heq : AxisPressure.speed p z x = 2+Density.geom x+Density.mean p x+
      (1-Density.share p x z)*saddleLoss p x := by
    rw [AxisPressure.speed,Density.slope,saddleLoss]
    ring
  rw [heq]
  linarith only [hm,hl,ha]

end Patterns.Weighted.AxisFlow
