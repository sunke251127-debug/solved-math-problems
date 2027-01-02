import Patterns.AxisFlowTailFiveEdge

/-!
# Controlling length by a quadratic in the radius

At width four the extra cost per pair is one.
The linear activity bound and the saddle equation
convert this cost to a multiple of the squared total radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem quad_speed (hx : 0 < x) (hu : x ≤ 1/4) (hz : 0 < z) :
    speed 4 z x ≤ 2+3*x+4*z*x^2 := by
  have hh : x < 1 := by linarith only [hu]
  have hn : 0 < (4:ℕ) := by decide
  have hg : Density.geom x ≤ 4/3*x := by
    rw [Density.geom,div_le_iff₀ (sub_pos.mpr hh)]
    linarith only [mul_le_mul_of_nonneg_left hu hx.le]
  have hf := (Density.share_bounds hn hx hh hz).2
  have hl := mul_le_of_le_one_left (Density.mean_nonneg hn hx hh) hf.le
  have hm := power_share (by decide : 2 ≤ 4) hx hh hz
  rw [AxisPressure.speed,Density.slope,Density.cost,Nat.cast_ofNat]
  norm_num at hm
  linarith only [hg,hl,Density.mean_le_geom hn hx hh,hm,hx]

theorem SaddleAt.quad_length (h : SaddleAt c z x) (hp : c.p=4) (hk : 10^160 ≤ c.k)
    (hz : 0 < z) (ht : z ≤ 6000000000000*c.k) (hm : (slotsAt c:ℝ)*x ≤ 3000000000000) :
    c.n ≤ 2*c.k+10^45 := by
  have hn : c.n ≤ usable c+1 := by
    unfold usable offset
    split <;> omega
  obtain ⟨hl,ht',hv⟩ := slot_range c
  have hx := h.1.1
  have hs := slots_pos c
  have hr : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (show slotsAt c ≤ c.k+1 by omega)
  have ha : (c.n:ℝ) ≤ (usable c:ℝ)+1 := by exact_mod_cast hn
  have hb : (10:ℝ)^160 ≤ slotsAt c := by exact_mod_cast hk.trans hl
  have hu : x ≤ 1/4 := by linarith only [hm,mul_le_mul_of_nonneg_right hb hx.le]
  have he : z ≤ 6000000000000*(slotsAt c:ℝ) :=
    ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (by norm_num))
  have hf := mul_le_mul_of_nonneg_right he (show 0 ≤ x^2*(slotsAt c:ℝ) by positivity)
  have hw : speed c.p z x ≤ 2+3*x+4*z*x^2 := by
    rw [hp]
    exact quad_speed hx hu hz
  have hg : (c.n:ℝ) ≤ 2*(c.k:ℝ)+10^45 := by
    linarith only [ha,h.balance,hr,hm,hf,mul_le_mul_of_nonneg_right hw hs.le,
      pow_le_pow_left₀ (mul_nonneg hs.le hx.le) hm 2]
  exact_mod_cast hg

end Patterns.Weighted.AxisFlow
