import Patterns.AxisFlowArcResponse
import Patterns.AxisBandSlopes

/-!
# A quadratic remainder for the neighboring count

The three products use a single normalization.
At a contact the linear part of a length change
is bounded by the purely quadratic remainder.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

variable (A : ArcPanel)

def arcLinear (k : ℕ) (f g : ℕ → ℝ) :=
  g (k-1)*f (k+1) + f (k-1)*g (k+1) - 2*g k*f (k-1)*f (k+1)

def arcRemainder (k : ℕ) (f g : ℕ → ℝ) :=
  g k^2*f (k-1)*f (k+1) - g (k-1)*g (k+1)

theorem ArcPanel.delta_minor {d : LocalAxis.Side} (h : Point P K d z c) :
    A.amplify*bendAt c.k (A.delta c z) ≤
      A.delta c z c.k^2 - A.delta c z (c.k-1)*A.delta c z (c.k+1) := by
  have he := ratio_minor h (A.dir.close c.n)
  have ht := mul_le_mul_of_nonneg_left he
    (sq_nonneg (A.amplify*A.dir.factor A.radius))
  unfold bendAt ArcPanel.delta
  linarith only [ht]

theorem ArcPanel.val_pos (h : Supported c z) :
    0 < A.val c z (c.k-1)*A.val c z (c.k+1) := by
  rw [A.product]
  exact div_pos (mul_pos h.1 h.2.2) (sq_pos_of_pos h.2.1)

theorem ArcPanel.minor {d : LocalAxis.Side} (h : Point P K d z c) :
    arcLinear c.k (A.val c z) (A.change c z) ≤
      arcRemainder c.k (A.val c z) (A.change c z)/A.amplify := by
  rw [le_div_iff₀ A.amplify_pos]
  have ht := mul_le_mul_of_nonneg_left (A.delta_minor h) (A.val_pos h.rows).le
  unfold arcLinear arcRemainder ArcPanel.change
  rw [A.center h.rows.2.1]
  unfold bendAt at ht
  linarith only [ht]

end Patterns.Weighted.AxisFlow
