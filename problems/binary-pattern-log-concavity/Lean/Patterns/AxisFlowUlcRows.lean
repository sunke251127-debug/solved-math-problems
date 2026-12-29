import Patterns.AxisFlowUlcOrderAll

/-!
# Finite-order ultra-log-concavity for the original hit counts

The actual row has r = k + rowShift and s = k + degreeShift.
Both endpoint conventions meet the same slot bound. This removes
the central-row assumption from the paired gap estimate in this range.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

variable {c : Center}

theorem hit_ulc_at (hp : 2 ≤ c.p) (hs : 7 ≤ k+degreeShift c) :
    HitULC (k+rowShift c) (hitCoeff c k) := by
  have hb : boundary c ≤ 1 := by unfold boundary; split <;> omega
  have hr : k+rowShift c ≤ k+degreeShift c+1 := by
    have he : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
    omega
  exact line_ulc hp hb hs hr c.n

theorem hit_ulc (hp : 2 ≤ c.p) (hs : 7 ≤ orderAt c) :
    HitULC (slotsAt c) (hitCoeff c c.k) :=
  hit_ulc_at hp hs

theorem hit_pair_gap (hp : 2 ≤ c.p) (hk : 7 ≤ c.k)
    (h : HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1)))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(A*z+B/4) ≤ c.gap z :=
  hit_gap h (hit_ulc hp (hk.trans (slot_range c).2.1)) ha hb hz hi

theorem first_pair_gap (hp : 2 ≤ c.p) (hk : 7 ≤ c.k)
    (h : HitPairs c.k (4/5) 0 (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1)))
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference 1 1 z < c.gap z :=
  hit_first h (hit_ulc hp (hk.trans (slot_range c).2.1)) hz hi

end Patterns.Weighted.AxisFlow
