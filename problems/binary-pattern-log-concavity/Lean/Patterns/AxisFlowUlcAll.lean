import Patterns.AxisFlowUlcOneLocal

/-!
# Ultra-log-concavity of the hit row at every positive width

The width-one support may start away from zero. All positive
widths share the same order-r comparison, including empty rows and
all boundary counts. The applied theorem uses the actual coefficient
definition for every one of the four directions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem one_line_ulc (hb : b ≤ 1) (s n r : ℕ) : HitULC r (hitLine 1 b s n r) := by
  refine ulc_of_local (line_nn 1 b s n r) ?_ (one_line_interval hb s n r)
    (fun _ hi hz => one_line_local hb hi hz)
  intro i hi
  have he := (one_line_room hb hi).1
  omega

theorem all_line_ulc (hp : 1 ≤ p) (hb : b ≤ 1) (hr : r ≤ s+1) (n : ℕ) :
    HitULC r (hitLine p b s n r) := by
  rcases hp.eq_or_lt with he|he
  · subst p
    exact one_line_ulc hb s n r
  exact line_ulc he hb hr n

theorem all_hit_ulc_at (c : Center) (k : ℕ) :
    HitULC (k+rowShift c) (hitCoeff c k) := by
  have hb : boundary c ≤ 1 := by unfold boundary; split <;> omega
  have hr : k+rowShift c ≤ k+degreeShift c+1 := by
    have he : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
    omega
  exact all_line_ulc c.hp hb hr c.n

theorem all_hit_ulc (c : Center) : HitULC (slotsAt c) (hitCoeff c c.k) :=
  all_hit_ulc_at c c.k

theorem all_hit_adjacent (c : Center) (hi : 1 ≤ i) :
    ((i:ℝ)+1)*((slotsAt c:ℝ)-i+1)*(hitCoeff c c.k (i-1)*hitCoeff c c.k (i+1)) ≤
      (i:ℝ)*((slotsAt c:ℝ)-i)*hitCoeff c c.k i^2 :=
  hit_adjacent (all_hit_ulc c) hi

theorem all_pair_gap {c : Center}
    (h : HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1)))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(A*z+B/4) ≤ c.gap z :=
  hit_gap h (all_hit_ulc c) ha hb hz hi

end Patterns.Weighted.AxisFlow
