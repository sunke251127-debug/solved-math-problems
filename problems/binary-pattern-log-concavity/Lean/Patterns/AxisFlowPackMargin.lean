import Patterns.AxisFlowPackTransfer
import Patterns.AxisFlowPackCover

/-!
# From the certified cubic to a uniform variance bound

Only the first term has to be nonnegative when taking
the square root. The other factor can have either sign.
After division by a strictly positive quantity the bound
is exactly the desired estimate for the squared slope.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g x y u z t e a b w k d m r l : ℝ}

theorem sign_of_square (hw : 0 < w) (hm : 0 ≤ m)
    (he : e^2*l = w^2) (hd : 0 ≤ l*m^2-(r-w*m)^2) :
    e*r ≤ (1+e)*w*m := by
  have ht : e*(r-w*m) ≤ w*m := by
    apply le_of_sq_le_sq _ (mul_nonneg hw.le hm)
    rw [mul_pow,mul_pow,← he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hd) (sq_nonneg _)
  linarith only [ht]

theorem Point.margin (h : Point p x u y) (ht : 0 ≤ t)
    (he : e^2*level p u y t = tail p u y^2) (hc : 0 ≤ valueAt (form p u y) t) :
    (1+e)*(1+Density.geom x)/2048 ≤ Density.slope p x e^2-Density.spread p x e := by
  have hh := h.den
  have hl := h.level_pos ht
  have hw := h.tail_pos
  have hb := baseline_pos (Nat.cast_nonneg (α:=ℝ) p) (Density.geom_pos h.pos h.upper).le
  have hm : 0 ≤ firstTerm p u y t := by
    rw [h.first_eq he]
    positivity
  rw [form_eq] at hc
  have hr := sign_of_square hw hm he hc
  rw [h.first_eq he,h.second_eq] at hr
  rw [← sub_nonneg,surplus,sub_nonneg]
  apply le_of_mul_le_mul_left _ (show 0 < 2048*u^2*level p u y t*tail p u y by positivity)
  linear_combination hr

theorem margin (hp : 2 ≤ p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z)
    (ht : z ≤ 1187800) (hc : Covered p (Density.geom x)) :
    (1+Density.share p x z)*(1+Density.geom x)/2048 ≤
      Density.slope p x (Density.share p x z)^2-Density.spread p x (Density.share p x z) := by
  have hl : 0 ≤ z/1187800 := by positivity
  obtain ⟨u,y,hh,hr,hb⟩ := hc.bound hl (by linarith only [ht])
  have h : Point p x u y := ⟨hp,hx,hu,hh,hr⟩
  exact h.margin hl (h.share_eq hz) hb

end Packed
end Patterns.Weighted.AxisFlow
