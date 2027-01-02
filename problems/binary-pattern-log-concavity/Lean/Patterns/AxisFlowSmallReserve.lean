import Patterns.AxisFlowSmallShare
import Patterns.AxisFlowCompactExcess

/-!
# The share cannot vanish faster than the reciprocal slot count

Even width one retains a lower bound that is uniform in
the positive activity up to 1187800. Its source is the
integer spacing between the saddle equation and the
support threshold.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem one_reserve {r : ℝ} (hr : 1000000000000000000 ≤ r) (he : 0 ≤ e)
    (hg : g ≤ 820000000*e^2) (hs : 1 ≤ r*(2*g+e)) :
    99999999/100000000 ≤ r*e := by
  have hp : 0 < r := by linarith only [hr]
  by_cases hh : 1 ≤ r*e
  · exact le_trans (by norm_num) hh
  have hl := (lt_of_not_ge hh).le
  have ht : e ≤ 1/1000000000000000000 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hr he]
  linarith only [hs,mul_le_mul_of_nonneg_left hg hp.le,
    mul_le_mul_of_nonneg_right hl he,ht]

theorem SaddleAt.one_reserve (h : SaddleAt c z x) (hp : c.p=1)
    (hk : 1000000000000000000 ≤ c.k) (hn : c.n < 163*c.k)
    (hz : 0 < z) (ht : z ≤ 1187800) (hs : AxisBand.Supported c z) :
    99999999/100000000 ≤ (slotsAt c:ℝ)*Density.share 1 x z := by
  obtain ⟨hx,hu⟩ := h.1
  have he := (Density.share_bounds (by decide : 0 < 1) hx hu hz).1
  apply AxisFlow.one_reserve (r:=(slotsAt c:ℝ)) (g:=Density.geom x)
    (by exact_mod_cast hk.trans (slot_range c).1) he.le
  · have hw : x ≤ 5000000*Density.share 1 x z^2 := by
      have h₁ : x+4*z ≤ 5000000 := by linarith only [ht,hu]
      exact (share_one_identity hx hu hz).symm.le.trans
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    have hg : Density.geom x ≤ 164*x := by
      rw [Density.geom,div_le_iff₀ (sub_pos.mpr hu)]
      linarith only [mul_le_mul_of_nonneg_left (h.radius_bound hz hn) hx.le]
    linarith only [hg,hw]
  have hl : 3*(slotsAt c:ℝ)+1 ≤ 2*((usable c:ℝ)+1) := by
    exact_mod_cast (show 3*slotsAt c+1 ≤ 2*(usable c+1) from first_length hp hz.le hs)
  have hb := h.balance
  rw [hp,speed_one] at hb
  linarith only [hl,hb]

end Patterns.Weighted.AxisFlow
