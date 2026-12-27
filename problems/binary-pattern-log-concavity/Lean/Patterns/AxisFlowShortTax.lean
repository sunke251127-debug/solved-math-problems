import Patterns.AxisFlowShortPlain
import Patterns.AxisFlowShortRatio

/-!
# One allowance for both sources of error

The same number covers the cost of forbidden single
steps and the ratio of successive upper bounds for
dimer counts. It is common to all three scores.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Space Finset

variable {p s n r d a b i j t k l m : ℕ} {x y q z E L U : ℝ}

def allowanceAt (p t m : ℕ) (x z : ℝ) :=
  (m:ℝ) * (1+z/(t.choose 2:ℝ)) * discount p t x

theorem allowance_nonnegative (hu : x ≤ 1) (hz : 0 ≤ z) (p t m : ℕ) :
    0 ≤ allowanceAt p t m x z :=
  mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu) _)

theorem allowance_walk (hu : x ≤ 1) (hz : 0 ≤ z) (hm : r ≤ m) (p t : ℕ) :
    (r:ℝ)*discount p t x ≤ allowanceAt p t m x z := by
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hu) _)
  have he : (r:ℝ) ≤ m := Nat.cast_le.mpr hm
  exact he.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem allowance_pair (hu : x ≤ 1) (p t m : ℕ) (z : ℝ) :
    z * ((m:ℝ)*(1/(t.choose 2:ℝ)*discount p t x)) ≤ allowanceAt p t m x z := by
  unfold allowanceAt
  have he : 0 ≤ (m:ℝ)*discount p t x :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hu) _)
  simp only [div_eq_mul_inv]
  linarith only [he]

theorem upper_dimer (hb : b ≤ 1) (hr : 1 ≤ r) (hm : r ≤ m) (hs : 1 ≤ s)
    (ht : 2 ≤ t) (hp : t ≤ p) (hx : 0 ≤ x) (hu : x ≤ 1) (hz : 0 ≤ z)
    (hl : 2 ≤ (p:ℝ)*x) (hn : (n:ℝ)*x ≤ ↑(s+r:ℕ)) (hi : 2*i ≤ r) :
    z^i*term p b s n r i b ≤ allowanceAt p t m x z ^ i * shifted n (s+r) 0 := by
  have hd := dimer_power ht hp hx hu hl hn (by omega : 2*i ≤ s+r)
  have he := (term_upper hb hr hm hs p n i).trans
    (mul_le_mul_of_nonneg_left hd (show 0 ≤ (m:ℝ)^i by positivity))
  have ht := mul_le_mul_of_nonneg_left he (pow_nonneg hz i)
  rw [← mul_assoc _ _ (shifted _ _ _),← mul_assoc _ _ (shifted _ _ _),
    ← mul_pow,← mul_pow] at ht
  have ha := allowance_pair hu p t m z
  have hq : 0 ≤ discount p t x := pow_nonneg (sub_nonneg.mpr hu) _
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ha i) (LongPattern.shift_nonnegative _ _ _))

end Patterns.Weighted.AxisFlow
