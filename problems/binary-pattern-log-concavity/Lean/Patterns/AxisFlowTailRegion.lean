import Patterns.AxisFlowTailOutside

/-!
# An integer condition for all weights

Use the integer sufficient condition for the
density comparison. It also ensures that the
trial score at high weights is available with
the required scale.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Eventual

variable {P K J p k n r s i j : ℕ} {c : Center} {x y z t u v w a b d e f g h q m l M V A B D E L R : ℝ}

theorem tail_size (hp : 1 ≤ P) (hw : P ≤ p) (hl : 55 ≤ p)
    (hr : (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35))) :
    K ≤ 11555 ∧ K*P ≤ 268*p := by
  have hj := le_firstOddAtLeast K
  constructor
  · by_contra! hk
    have hx := (Nat.mul_le_mul_right P (show 11557 ≤ firstOddAtLeast K+1 by omega)).trans hr
    omega
  have ht := (Nat.mul_le_mul_right P (show K ≤ firstOddAtLeast K+1 by omega)).trans hr
  omega

theorem tail_low_test (P : ℕ) (hk : K ≤ 89) :
    (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)) := by
  have hh : firstOddAtLeast K ≤ 89 := by
    unfold firstOddAtLeast
    split <;> omega
  exact le_max_of_le_right (Nat.mul_le_mul (by omega) (by omega))

theorem tail_region (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hr : (firstOddAtLeast K+1)*P ≤ max 11556 (90*(P+35)))
    (hc : c.fits P K) (hw : 55 ≤ c.p) (hh : 1000000000000000000 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : reference P K z < c.gap z := by
  obtain ⟨hu,hs⟩ := tail_size hp hc.1 hw hr
  exact tail_wide hp hk (by omega) (.test hr) hc hw hh hs hz hi

end Patterns.Weighted.AxisFlow
