import Patterns.AxisFlowShortFloor
import Patterns.AxisFlowShortGap

/-!
# A weight-independent lower bound

The activity restriction bounds the argument of the
logarithm by the sixth power of the score plus two.
Both comparisons retain the original starting cutoffs.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low

variable {Z : ℝ} {P K p n k i j r s t : ℕ} {c : Center} {x z e : ℝ}

theorem scale_activity (hP : 1 ≤ P) (hc : c.fits P K) (hz : 0 ≤ z)
    (ht : z/(P:ℝ)^2 < 85*((c.k:ℝ)+1)*((firstOddAtLeast K:ℝ)+2)) :
    z/(c.p:ℝ)^2 ≤ 85*((c.k:ℝ)+2)^2 := by
  have h₀ : 0 < P := hP
  have hj : (firstOddAtLeast K:ℝ) ≤ c.k+1 := by
    exact_mod_cast (odd_le_succ K).trans (Nat.add_le_add_right hc.2 1)
  apply (div_le_div_of_nonneg_left hz (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hc.1) 2)).trans
  linarith only [ht,mul_le_mul_of_nonneg_left hj (show 0 ≤ (c.k:ℝ)+1 by positivity)]

theorem charge_limit (hk : 278 ≤ k) (hx : 0 ≤ x) (ht : x ≤ 3400*((k:ℝ)+2)^2) :
    Real.log (charge k x) ≤ 6*Real.log ((k:ℝ)+2) := by
  have hf := charge_floor k hx
  have hk' : (278:ℝ) ≤ k := by exact_mod_cast hk
  have hh : 78400 ≤ ((k:ℝ)+2)^2 := by
    have he := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 280)
      (show (280:ℝ) ≤ (k:ℝ)+2 by linarith only [hk'])
    linarith only [he]
  have hb : 16*(1+x) ≤ ((k:ℝ)+2)^4 := by
    linarith only [ht,hh,mul_le_mul_of_nonneg_right hh (sq_nonneg ((k:ℝ)+2))]
  have he : charge k x ≤ ((k:ℝ)+2)^6 := by
    unfold charge
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ((k:ℝ)+2))]
  have hu := Real.log_le_log (by linarith only [hf] : 0 < charge k x) he
  rwa [Real.log_pow,Nat.cast_ofNat] at hu

def AboveFloor (c : Center) : Prop :=
  (c.p:ℝ)*(2*(c.k:ℝ)-2) < 8*(c.n:ℝ)*Real.log ((c.k:ℝ)+2)

theorem above_floor (hP : 1 ≤ P) (hc : c.fits P K) (hp : 55 ≤ c.p) (hk : 278 ≤ c.k)
    (hn : ShortWord c) (hz : 0 ≤ z) (hg : c.gap z ≤ reference P K z) : AboveFloor c := by
  have ht := floor_of_le (t:=c.p/4) (by omega) (by omega) (by omega) hz hg
  have hu := scale_activity hP hc hz (short_contact hP hc hp hk hn hz hg)
  have hv : 0 < (c.p:ℝ)^2 := by
    have h₀ : 0 < c.p := by omega
    positivity
  have hh : 0 < ((c.p/4).choose 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ c.p/4 by omega)
  have hm : z/((c.p/4).choose 2:ℝ) ≤ 3400*((c.k:ℝ)+2)^2 := by
    rw [div_le_iff₀ hv] at hu
    rw [div_le_iff₀ hh]
    linarith only [hu,mul_le_mul_of_nonneg_left (quarter_choose hp)
      (sq_nonneg ((c.k:ℝ)+2))]
  have he := charge_limit hk (by positivity) hm
  have hq : 3*(c.p:ℝ) ≤ 4*↑(c.p-c.p/4:ℕ) := by
    exact_mod_cast (by omega : 3*c.p ≤ 4*(c.p-c.p/4))
  have hk' : (1:ℝ) ≤ c.k := by exact_mod_cast c.hk
  unfold AboveFloor
  unfold lengthFloor at ht
  linarith only [ht,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) c.n),
    mul_le_mul_of_nonneg_right hq (show 0 ≤ 2*(c.k:ℝ)-2 by linarith only [hk'])]

end Patterns.Weighted.AxisFlow
