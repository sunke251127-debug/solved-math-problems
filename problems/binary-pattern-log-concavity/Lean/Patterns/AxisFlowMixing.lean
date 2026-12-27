import Patterns.AxisFlowPanel

/-!
# Adding one step to the variance bound

The cap is tested at the midpoint of a common interval of
width p. Each branch contributes its own variance plus at
most p²/4. The actual mixture mean only lowers that bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {f : ℕ → ℝ} {s : ℕ} {l u v p : ℝ}

theorem panel_of_range (hf : 0 < f s) (hg : 0 < f (s+1))
    (hl : l ≤ freeMean f s) (hu : freeMean f s ≤ u)
    (hw : u-l ≤ p) (hn : 0 ≤ spread f s) (hv : spread f s+p^2/4 ≤ v) :
    Panel s l u v f := by
  have ht : (freeMean f s-(l+u)/2)^2 ≤ p^2/4 := by
    have hh := mul_nonneg (show 0 ≤ p+2*freeMean f s-l-u by linarith)
      (show 0 ≤ p-2*freeMean f s+l+u by linarith)
    linarith only [hh]
  refine ⟨?_,?_,around_lower hf hg hn,?_⟩
  · rw [← mean_mul hf]
    exact mul_le_mul_of_nonneg_right hl hf.le
  · rw [← mean_mul hf]
    exact mul_le_mul_of_nonneg_right hu hf.le
  rw [around_eq hf hg]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht,hv]) hf.le

theorem Panel.mean (h : Panel s l u v f) (hf : 0 < f s) :
    l ≤ freeMean f s ∧ freeMean f s ≤ u :=
  ⟨(le_div_iff₀ hf).mpr h.lo,(div_le_iff₀ hf).mpr h.hi⟩

theorem Panel.variance (h : Panel s l u v f) (hf : 0 < f s) (hg : 0 < f (s+1)) :
    0 ≤ spread f s ∧ spread f s ≤ v := by
  have hh := h.nn (freeMean f s)
  have he := h.cap
  rw [around_eq hf hg,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hh
  rw [around_eq hf hg] at he
  exact ⟨nonneg_of_mul_nonneg_left hh hf,(le_add_of_nonneg_right
    (sq_nonneg _)).trans (le_of_mul_le_mul_right he hf)⟩

end Patterns.Weighted.AxisFlow
