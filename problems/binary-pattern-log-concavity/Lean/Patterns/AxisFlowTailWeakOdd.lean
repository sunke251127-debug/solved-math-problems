import Patterns.AxisFlowTailWeakGap

/-!
# The odd comparison for starting widths at most three

For activities beyond the compact range the odd
score 123 already beats the loss at widths two
and three, even with starting width three.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem weak_odd (hp : 1 ≤ P) (hw : P ≤ 3) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hz : 1187800 ≤ z) : reference P K z < -(z/1000) := by
  have hn : 0 ≤ z := by linarith only [hz]
  have he : (P:ℝ) ≤ 3 := by exact_mod_cast hw
  have ha := div_le_div_of_nonneg_left hn (by positivity : 0 < (P:ℝ)^2)
    (pow_le_pow_left₀ (Nat.cast_nonneg P) he 2)
  have hb := odd_upper (by decide : 123%2=1) (by decide : 123 ≤ 123+1)
    (show 0 ≤ z/(P:ℝ)^2 by positivity)
  apply lt_of_le_of_lt (FiniteAxis.le_odd hp hk hn (le_refl P) hu (by decide))
  rw [Nat.cast_ofNat] at hb
  linarith only [ha,hb,hz]

theorem weak_all (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hc : c.fits P K) (hl : c.p=2 ∨ c.p=3) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  rcases lt_or_ge z 1187800 with ht|ht
  · exact compact_score hp hk hc (by omega) hh hz ht hi
  exact (weak_odd hp (hc.1.trans (by omega)) hk hu ht).trans_le (weak_short hl (by omega) hz hi)

end Patterns.Weighted.AxisFlow
