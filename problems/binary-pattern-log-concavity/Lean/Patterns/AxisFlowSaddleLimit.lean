import Patterns.AxisFlowSaddleRange
import Patterns.AxisFlowSaddleCharge

/-!
# A logarithmic upper bound on the tilt

A radius below the stated floor would leave
too little dimer mass to change the ordinary
binomial comparison. This applies before either
directional slope test.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density Set

variable {P K p n k r s a b i j : ℕ} {c : Center} {x y z w v d t e q u g l : ℝ}

theorem saddle_cut (hp : 55 ≤ c.p) (hk : 278 ≤ c.k) (hn : 2*c.k+c.p ≤ c.n+2)
    (hz : 0 < z) (hl : z/(c.p:ℝ)^2 ≤ 85*((c.k:ℝ)+2)^2) (h : SaddleAt c z x)
    (hg : c.gap z ≤ reference P K z) : 1 < ((c.k:ℝ)+2)^10*x^c.p := by
  by_contra! he
  have hx := h.1.1
  have hu := h.1.2
  have hw : 280 ≤ (c.k:ℝ)+2 := by exact_mod_cast (by omega : 280 ≤ c.k+2)
  have ht : 10 ≤ -(c.p:ℝ)*Real.log x := by
    have ha : 1 ≤ Real.log ((c.k:ℝ)+2) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (Real.exp_one_lt_three.le.trans (by linarith only [hw]))
    have hb := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity),Real.log_one,Real.log_pow,
      Real.log_pow,Nat.cast_ofNat] at hb
    linarith only [ha,hb]
  have hv := reserved_count hx hu (show 278 ≤ (c.k:ℝ) by exact_mod_cast hk)
    (show 2*(c.k:ℝ)+53 ≤ c.n by exact_mod_cast (by omega : 2*c.k+53 ≤ c.n))
    (h.small_length hp hk hz hl he)
  obtain ⟨ha,hb⟩ := reserved_range hx hu
  have hr := row_error_large (t:=c.p/4) (by omega) (by omega) (by omega) ha.le hb.le
    hz.le (reserved_width hp hx hu ht) hv hg
  have hf := charge_floor c.k (show 0 ≤ z/((c.p/4).choose 2:ℝ) by positivity)
  have hd := reserved_discount hx hu hw he (by linarith only [hf] :
    0 < charge c.k (z/((c.p/4).choose 2:ℝ))) (reserved_cost hp hk hz hl)
  unfold charge at hd
  unfold rowError allowanceAt at hr
  push_cast at hr
  linarith only [hr,hd]

theorem SaddlePoint.count_pos (h : SaddlePoint c z x) (hr : h.range) :
    0 < c.row z c.k := by
  have hp := hr.1
  have hn := hr.2.2.1
  exact (c.support_fixed h.weight.le (by omega) _).mpr (by split <;> omega)

theorem SaddlePoint.power (h : SaddlePoint c z x) (hr : h.range) :
    1 < ((c.k:ℝ)+2)^10*x^c.p := by
  have hg := hr.2.2.2.2.2.2
  rw [h.score_eq (h.count_pos hr)] at hg
  exact saddle_cut hr.1 hr.2.1 hr.2.2.1 h.weight hr.2.2.2.2.2.1 h.center hg

theorem SaddlePoint.tilt (h : SaddlePoint c z x) (hr : h.range) :
    -(c.p:ℝ)*Real.log x < 10*Real.log ((c.k:ℝ)+2) := by
  have hx := h.center.1.1
  have ht := Real.log_lt_log one_pos (h.power hr)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_one,Real.log_pow,
    Real.log_pow,Nat.cast_ofNat] at ht
  linarith only [ht]

end Patterns.Weighted.AxisFlow
