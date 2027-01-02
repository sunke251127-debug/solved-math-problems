import Patterns.AxisFlowSpareSlots

/-!
# All weights at actual width four

The improved lower bound meets the line already below 28/5. Combined with the path estimates it leaves just width five for the third ray.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Spare

theorem gap {w : Center} (hp : 4 ≤ w.p) (hk : 4 ≤ w.k) (hz : 0 ≤ z)
    (ha : ApartRows (w.atWeight z hz).model w.p) (hi : 0 < w.row z w.k) :
    -(5*z^3) ≤ 56*(z+5)^2*w.gap z := by
  have hh : -(5*z^3*w.row z w.k^2) ≤ 56*((w.k:ℝ)+1)*(z+5)^2*
      (w.row z w.k^2-w.row z (w.k-1)*w.row z (w.k+1)) :=
    words (w.atWeight z hz) hp ha hk w.hn
  have he : w.gap z*w.row z w.k^2 = ((w.k:ℝ)+1)*
      (w.row z w.k^2-w.row z (w.k-1)*w.row z (w.k+1)) := by
    rw [Center.gap,mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hi)
  rw [mul_assoc _ (w.gap z),he]
  linarith only [hh]

theorem cost (hz : 28/5 ≤ z) : 56*(z+5)^2*(2/3-4*z/27) < -(5*z^3) := by
  linarith only [hz,sq_nonneg (z-28/5),pow_nonneg (sub_nonneg.mpr hz) 3]

theorem high {w : Center} (hp : 4 ≤ w.p) (hk : 4 ≤ w.k) (hz : 28/5 ≤ z)
    (ha : ApartRows (w.atWeight z (by linarith only [hz])).model w.p)
    (hi : 0 < w.row z w.k) : 2/3-4*z/27 < w.gap z := by
  have hz' : 0 ≤ z := by linarith
  exact lt_of_mul_lt_mul_left ((cost hz).trans_le (gap hp hk hz' ha hi)) (by positivity)

theorem four {w : Center} (hp : w.p=4) (hk : 4 ≤ w.k) (hz : 0 ≤ z)
    (hi : 0 < w.row z w.k) : 2/3-4*z/27 < w.gap z := by
  rcases le_or_gt z 1 with h|h
  · rw [← Trio.reference_line hz]
    exact unit_strict (by decide) le_rfl ⟨hz,h⟩ w ⟨by omega, w.hk⟩ hi
  rcases le_or_gt z (28/5) with hu|hu
  · exact PathLine.four hp hk h.le hu hi
  exact high hp.ge hk hu.le (apart_at_four hp hz) hi

theorem just_five : valid 3 1 = Set.Ici 0 ↔ PathLine.Five := by
  rw [PathLine.remaining]
  exact and_iff_right (fun z hz _ _ hp hk _ hi =>
    (four hp hk (by linarith only [hz]) hi).le)

end Spare

end Patterns.Weighted.AxisFlow
