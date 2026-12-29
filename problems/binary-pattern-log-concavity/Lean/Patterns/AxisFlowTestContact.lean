import Patterns.AxisFlowTestWave
import Patterns.AxisFlowCompactExcess

/-!
# A negative integral for every choice of radius and scale

The scale may be fixed at the positive bulk root. The
loss of 10^(-12) absorbs the reciprocal slot count at
all cutoffs used in the large-column reduction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Set

variable {p P K n : ℕ} {c : Center} {x y z a b d t m e g u v : ℝ}

theorem test_negative (hk : 1000000000000000000 ≤ c.k) (hz : 0 ≤ z)
    (hi : 0 < c.row z c.k) (hb : 0 ≤ b) (ht : b ≤ 1) (hg : c.gap z ≤ b)
    (hx : 0 < x) (hu : x < 1) (ha : 0 < a) :
    (arcScan x c.n (testWave c z a (b+1/10^12))).re < 0 := by
  obtain ⟨hs,hr,hv⟩ := slot_range c
  have hh : (slotsAt c:ℝ) ≤ (c.k:ℝ)+1 := by
    exact_mod_cast (by omega : slotsAt c ≤ c.k+1)
  rw [test_value c hz hx hu]
  exact mul_neg_of_neg_of_pos
    (test_sign (slots_pos c) hh hb ht ha (c.row_nonneg _ hz) hi (c.row_nonneg _ hz)
      hg (slot_loss hk)) (pow_pos hx _)

def testAt (c : Center) (z x b : ℝ) :=
  (arcScan x c.n (testWave c z (Density.base c.p z x) (b+1/10^12))).re

theorem SaddleAt.test_neg (h : SaddleAt c z x) (hk : 1000000000000000000 ≤ c.k)
    (hz : 0 < z) (hi : 0 < c.row z c.k) (hb : 0 ≤ b) (ht : b ≤ 1) (hg : c.gap z ≤ b) :
    testAt c z x b < 0 :=
  test_negative hk hz.le hi hb ht hg h.1.1 h.1.2
    (Density.base_pos (show 0 < c.p from c.hp) h.1.1 h.1.2 hz)

end Patterns.Weighted.AxisFlow
