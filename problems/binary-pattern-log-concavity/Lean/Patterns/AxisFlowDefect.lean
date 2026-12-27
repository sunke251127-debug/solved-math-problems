import Patterns.AxisFlowInner

/-!
# Pascal displacement of the mean

Moving by one lattice unit gives an exact defect
from translation. It is controlled by the variance of
the previous binomial order, at the shorter length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {s : ℕ}

theorem pascal_mean {f g : ℕ → ℝ} (hf : 0 < f (s+1))
    (hg : 0 < g s) (hg' : 0 < g (s+1))
    (h : f (s+1) = g (s+1) + g s) (h' : f (s+2) = g (s+2) + g (s+1)) :
    freeMean f (s+1) * (freeMean g s + ((s:ℝ)+1)) =
    (freeMean g (s+1) + ((s:ℝ)+1) + 1) * freeMean g s := by
  have hm : freeMean f (s+1)*(g (s+1)+g s) =
      (freeMean g (s+1) + ((s:ℝ)+1) + 1) * g (s+1) := by
    rw [← h,mean_mul hf,add_mul,add_mul,mean_mul hg',firstMoment,firstMoment,
      h',Nat.cast_add,Nat.cast_one]
    ring
  apply mul_right_cancel₀ hg.ne'
  rw [mul_assoc,add_mul,mean_mul hg,mul_assoc (freeMean g (s+1) + _ + 1),mean_mul hg,firstMoment]
  linear_combination ((s:ℝ)+1) * hm

theorem pascal_defect {f g : ℕ → ℝ} (hf : 0 < f (s+1))
    (hg : 0 < g s) (hg' : 0 < g (s+1))
    (h : f (s+1) = g (s+1) + g s) (h' : f (s+2) = g (s+2) + g (s+1)) :
    (1-(freeMean f (s+1)-freeMean g (s+1)))*freeMean g s*(freeMean g s+((s:ℝ)+1)) =
    ((s:ℝ)+1)*spread g s := by
  rw [spread]
  linear_combination -(freeMean g s) * pascal_mean hf hg hg' h h'

theorem shift_range {h p R v s d : ℝ}
    (hp : 4 ≤ p) (hr : 1 ≤ R) (hs : 0 ≤ s) (hu : s ≤ R)
    (hl : R*(2*p-1) ≤ h) (hn : 0 ≤ v) (hc : v ≤ R*p^2/4)
    (he : (1-d)*h*(h+s) = s*v) : 11/12 ≤ d ∧ d ≤ 1 := by
  have ht : 7/4*R*p ≤ h := by nlinarith
  have hr' : 0 < R := by linarith
  have hp' : 0 < p := by linarith
  have hh : 0 < h := lt_of_lt_of_le (by positivity) ht
  have hw := mul_self_le_mul_self (by positivity) ht
  have hq : 12*(s*v) ≤ h*(h+s) := by
    have hw' := mul_le_mul hu hc hn hr'.le
    linarith only [hw,hw',sq_nonneg (R*p),mul_nonneg hh.le hs]
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < h*(h+s) by positivity)
    linarith only [he,hq]
  apply le_of_mul_le_mul_right _ (show 0 < h*(h+s) by positivity)
  linarith only [he,mul_nonneg hs hn]

end Patterns.Weighted.AxisFlow
