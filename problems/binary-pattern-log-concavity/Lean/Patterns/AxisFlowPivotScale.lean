import Patterns.AxisFlowPivotWide

/-!
# Width ratios at minimum score one

Put the starting width back into the slope of the reference.
Below score four we use the exact low-score comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

variable {P : ℕ}

theorem scaled_slope (hp : 1 ≤ P) (hw : 1 ≤ p) {d : ℕ}
    (he : d*P^2 ≤ (p-1)^2) :
    4*(d:ℝ)/3 ≤ Ray.rate P 1*((p:ℝ)-1)^2 := by
  have hh : (d:ℝ)*P^2 ≤ ((p-1:ℕ):ℝ)^2 := by exact_mod_cast he
  rw [Nat.cast_sub hw,Nat.cast_one] at hh
  have ht : 0 < P := by omega
  rw [Ray.rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  norm_num
  linarith only [hh]

theorem low_one (hp : 1 ≤ P) (hc : c.fits P 1)
    (hk : c.k ≤ 3) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P 1 z < c.gap z := by
  have hl : z ∈ cap P 1 := by
    rw [cap_unbounded hp le_rfl (show firstOddAtLeast 1 ≤ P from hp)]
    exact hz
  exact ScoreThree.through_three hp le_rfl hl hc hk hi

theorem wide_one (hp : 1 ≤ P) (hc : c.fits P 1) (hw : 24 ≤ c.p)
    (he : 384*P^2 ≤ (c.p-1)^2) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P 1 z < c.gap z := by
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one hp hc hk hz hi
  have ha := (Ray.rate_pos hp 1).le
  have hh := scaled_slope (p:=c.p) hp c.hp he
  rw [show 4*((384:ℕ):ℝ)/3 = 512 by norm_num] at hh
  exact (lift_wide hw hk ha hh).strict hp (by omega) ha le_rfl hz hi

theorem tall_one (hp : 1 ≤ P) (hw : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (he : 150*P^2 ≤ (c.p-1)^2) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    reference P 1 z < c.gap z := by
  have ha := (Ray.rate_pos hp 1).le
  have hh := scaled_slope (p:=c.p) hp c.hp he
  rw [show 4*((150:ℕ):ℝ)/3 = 200 by norm_num] at hh
  exact (lift_tall hw hk ha hh).strict hp (by omega) ha le_rfl hz hi

end Patterns.Weighted.AxisFlow
