import Patterns.RatioThree
import Patterns.JointEscape

/-!
# Strictness for every fixed center with full degree

This estimate holds for every finite score without a score
cutoff. It is pointwise in the center. A separate argument is
needed to put the eventual quantifier before an unbounded score.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint Filter Set

variable {P K m : ℕ} {c : Center}

theorem odd_margin (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P)
    (hc : c.fits P K) (hr : c.k+rowShift c = 2*m+1) :
    -Ray.rate P (firstOddAtLeast K) < extended c 0 := by
  rw [odd_scaled c hr,neg_lt_neg_iff]
  by_cases hn : c.n < offset c+(m+1)*c.p+(c.k+degreeShift c)+1
  · rw [right_entry c hr,shift_zero (by omega),mul_zero,zero_div]
    exact Ray.rate_pos hp _
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  obtain ⟨hl,he,hu⟩ := three c hr rfl hd
  rw [hl,he,hu]
  have hk := c.hk
  have ht := hc.2
  have hd' : degreeShift c ≤ 1 := by unfold degreeShift; split <;> omega
  exact leading hp hc.1 hj
    (firstOddAtLeast_le_of_odd (by omega) (by omega)) (by omega) (by omega)
    (by omega) d (mul_nonneg (by positivity) (LongPattern.shift_nonnegative _ _ _))

theorem strict_at_top (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P)
    (hc : c.fits P K) (hn : needed c ≤ c.n) :
    ∀ᶠ z : ℝ in atTop, reference P K z < c.gap z := by
  apply eventual c hp K ((needed_iff c).mp hn)
  by_cases hr : (c.k+rowShift c)%2 = 0
  · rw [even_scaled c hr]
    exact neg_neg_of_pos (Ray.rate_pos hp _)
  exact odd_margin (m:=(c.k+rowShift c)/2) hp hj hc (by omega)

theorem short (hp : 1 ≤ P) (hj : firstOddAtLeast K ≤ P)
    (h : ∃ᶠ z : ℝ in atTop, fails P K c z) : c.n < needed c := by
  obtain ⟨_,hc,_,_⟩ := h.exists
  by_contra! hl
  obtain ⟨_,he,hh⟩ := (h.and_eventually (strict_at_top hp hj hc hl)).exists
  exact hh.asymm he.2.2

end Patterns.Weighted.Ratio
