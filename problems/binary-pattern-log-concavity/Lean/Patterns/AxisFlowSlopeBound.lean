import Patterns.AxisFlowSlopeFrequency

/-!
# Absolute bounds for the nine real readings

All estimates are closed inequalities. Keeping the
coefficient separate from the absolute value lets
the last step use only rational arithmetic.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {k : ℕ} {c : Center} {F G H : ArcTriple}
  {a b d i j l m q o t u v w x y z B C D I E : ℝ}

def AbsBound (x b : ℝ) : Prop := |x| ≤ b

namespace AbsBound

theorem limits (h : AbsBound x a) : -a ≤ x ∧ x ≤ a := abs_le.mp h

theorem nonneg (h : AbsBound x a) : 0 ≤ a := (abs_nonneg x).trans h

theorem relax (h : AbsBound x a) (ha : a ≤ b) : AbsBound x b :=
  le_trans (show |x| ≤ a from h) ha

theorem add (h : AbsBound x a) (k : AbsBound y b) : AbsBound (x+y) (a+b) := by
  obtain ⟨hu,hv⟩ := h.limits
  obtain ⟨hw,hz⟩ := k.limits
  exact abs_le.mpr ⟨by linarith only [hu,hw],by linarith only [hv,hz]⟩

theorem sub (h : AbsBound x a) (k : AbsBound y b) : AbsBound (x-y) (a+b) := by
  obtain ⟨hu,hv⟩ := h.limits
  obtain ⟨hw,hz⟩ := k.limits
  exact abs_le.mpr ⟨by linarith only [hu,hz],by linarith only [hv,hw]⟩

theorem mul (h : AbsBound x a) (k : AbsBound y b) : AbsBound (x*y) (a*b) := by
  rw [AbsBound,abs_mul]
  exact mul_le_mul h k (abs_nonneg _) h.nonneg

theorem sq (h : AbsBound x a) : AbsBound (x^2) (a^2) := by
  rw [AbsBound,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem near (h : AbsBound (x-y) a) (hy : AbsBound y b) : AbsBound x (a+b) := by
  simpa only [sub_add_cancel] using h.add hy

theorem centered (h : AbsBound (x-y) E) (hy : AbsBound y b)
    (ha : AbsBound (a-1) E) : AbsBound (x-a*y) ((1+b)*E) := by
  rw [show x-a*y=(x-y)-(a-1)*y by ring]
  exact (h.sub (ha.mul hy)).relax (by linarith only [])

end AbsBound

end Patterns.Weighted.AxisFlow
