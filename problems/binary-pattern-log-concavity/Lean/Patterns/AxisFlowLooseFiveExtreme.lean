import Patterns.AxisFlowLooseAllRatios

/-!
# A fixed odd score for the large-activity test

Use score 123 for every cutoff up to 123. Its
linear term pays for the larger absolute constant
at width five, uniformly in the word length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Low AxisPressure

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem strip_odd (hk : 1000000000 ≤ k) (hx : 220000000000*((k:ℝ)+1) ≤ x) :
    oddGap 123 x < ((k:ℝ)+1)*(1-(1740000000+19000000*(x/(k:ℝ)^2))) := by
  have hp : 0 < k := by omega
  have hh : (1000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ x := by linarith only [hh,hx]
  have hm : 19000000*((k:ℝ)+1)*125 ≤ 3*(k:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k),hh]
  have hv := mul_le_mul_of_nonneg_right hm (show 0 ≤ x/(k:ℝ)^2 by positivity)
  have hr : (k:ℝ)^2*(x/(k:ℝ)^2)=x := by field_simp
  have ht := odd_upper (by decide : 123%2=1) (by omega : 123 ≤ k+1) hl
  rw [Nat.cast_ofNat] at ht
  linarith only [ht,hx,hv,hr,hh]

theorem strip_extreme (hp : 1 ≤ P) (hw : P ≤ 5) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hc : c.fits P K) (hl : 4 ≤ c.p) (hh : 1000000000 ≤ c.k)
    (hz : 0 ≤ z) (ht : 6000000000000*c.k ≤ z) : reference P K z < c.gap z := by
  have hm : (1000000000:ℝ) ≤ c.k := by exact_mod_cast hh
  have he : (P:ℝ) ≤ 5 := by exact_mod_cast hw
  have ha : 220000000000*((c.k:ℝ)+1) ≤ z/(P:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hm,ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg P) he 2)
      (show 0 ≤ (c.k:ℝ)+1 by positivity)]
  apply lt_of_le_of_lt (FiniteAxis.le_odd hp hk hz (le_refl P) hu (by decide))
  exact (strip_odd hh ha).trans_le (strip_gap hp hc.1 hl hh hz)

end Patterns.Weighted.AxisFlow
