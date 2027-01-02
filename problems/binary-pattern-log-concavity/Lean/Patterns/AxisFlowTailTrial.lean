import Patterns.AxisFlowTailBand

/-!
# A negative reference above the compact weight ceiling

Testing score 123 is legal at all cutoffs through
123. This one rational trial works up to starting
width 54 inclusive.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_trial (hp : 1 ≤ P) (hw : P ≤ 54) (hk : 1 ≤ K) (hu : K ≤ 123)
    (hz : 1187800 ≤ z) : reference P K z < 0 := by
  have he : 0 ≤ z := by linarith only [hz]
  have hx : (39:ℝ)/2*(39/2+1) < z/(P:ℝ)^2 := by
    have hh : (P:ℝ) ≤ 54 := by exact_mod_cast hw
    rw [lt_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg P) hh 2,hz]
  have ho : 123%2=1 := by decide
  apply lt_of_le_of_lt (FiniteAxis.le_odd hp hk he (le_refl P) hu ho)
  apply lt_trans (oddGap_strict (by decide : 1 ≤ 123) (by positivity) hx)
  have hl : (1:ℝ)/124 < loss 123 (39/2*(39/2+1)) := by
    apply lt_of_lt_of_le _ (trial_loss_lower (by norm_num : (0:ℝ) < 39/2) ho)
    norm_num [ratioRoot]
  rw [oddGap]
  apply mul_neg_of_pos_of_neg (by unfold scale; positivity)
  push_cast
  linarith only [hl]

theorem tail_long (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hw : 4 ≤ c.p) (hh : 10 ≤ c.k) (hs : 2*(K+1) ≤ c.k)
    (hz : 0 ≤ z) (hu : 3*(c.p:ℝ) ≤ z) (hl : LongWord c) :
    reference P K z < c.gap z := by
  by_contra! hg
  have ho := (loaded_contact hp hk hc hw hl hz hu hg).2.1
  have ht := index_cap hp hk hc hw hl ho hz hg
  have hm := Nat.mul_le_mul_right (slotsAt c-firstOddAtLeast K)
    (show 12 ≤ 3*c.p by omega)
  have hr := (slot_range c).1
  have hj := odd_le_succ K
  omega

end Patterns.Weighted.AxisFlow
