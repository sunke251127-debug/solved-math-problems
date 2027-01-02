import Patterns.AxisFlowOddScale
import Patterns.AxisFlowWider

/-!
# The score window for odd long-word contacts

A change of odd index pays for the entire shifted
argument once the product of the index difference and
the available length is large enough. This comparison
requires no upper bound on the activity.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Low

variable {l i M m r j n s : ℕ} {x y u : ℝ}

theorem odd_index (hj : j%2=1) (hr : r%2=1) (hm : j ≤ r)
    (hx : 0 ≤ x) (hy : x ≤ y) (h : ((j:ℝ)+2)*y ≤ ((r:ℝ)+2)*x) :
    oddGap j x ≤ oddGap r y := by
  obtain ⟨m,rfl⟩ : ∃ m, j=2*m+1 := ⟨j/2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, r=2*l+1 := ⟨r/2,by omega⟩
  apply odd_line (by omega) hx hy
  push_cast at h
  linarith only [h]

theorem keep_square (hn : 0 < n) (hm : j ≤ r) (hw : 4*s*(r+2) ≤ (r-j)*n) :
    (j:ℝ)+2 ≤ (r+2)*keep n s ^ 2 := by
  have ht : 4*(s:ℝ)*(r+2) ≤ ((r-j:ℕ):ℝ)*n := by exact_mod_cast hw
  rw [Nat.cast_sub hm] at ht
  have hh : (4*(s:ℝ)*(r+2))/n ≤ (r:ℝ)-j := (div_le_iff₀ (by positivity)).mpr ht
  have he : (4*(s:ℝ)*(r+2))/n = 2*(2*(s:ℝ)/n)*(r+2) := by ring
  rw [he] at hh
  unfold keep
  linarith only [hh,mul_nonneg (sq_nonneg (2*(s:ℝ)/n))
    (show 0 ≤ (r:ℝ)+2 by positivity)]

theorem pay_index (hj : j%2=1) (hr : r%2=1) (hm : j ≤ r)
    (hx : 0 ≤ x) (hn : 0 < n) (hk : 0 < keep n s)
    (hw : 4*s*(r+2) ≤ (r-j)*n) :
    oddGap j x ≤ oddGap r (x/keep n s^2) := by
  have hu : keep n s ≤ 1 := sub_le_self _ (by positivity)
  apply odd_index hj hr hm hx
  · rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right hx (pow_le_one₀ hk.le hu)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (keep_square hn hm hw) hx]

end Patterns.Weighted.AxisFlow
