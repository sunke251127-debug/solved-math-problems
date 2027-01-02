import Patterns.AxisFlowMoves
import Patterns.AxisFlowFullCost

/-!
# The all-dimer case uses the short length hypothesis

If neither neighbor has an ordinary tile, the
boundary choices must agree. Only this case of
the five moves needs the upper limit on length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem Strip.short_free (h : Strip p k s n a b)
    (ha : a=2*i) (hv : n=(i+1)*p+(s+2)+v) :
    15*(v+p) ≤ 4*p*(s+2) := by
  rcases h with ⟨hp,hk,hs,hl,hh,he,h₁,h₂,hn⟩
  have h₃ := Nat.mul_le_mul_right p (show k ≤ 2*(i+1) by omega)
  have h₄ := Nat.mul_le_mul_right p (show 15*(k+7) ≤ 16*(s+2) by omega)
  nlinarith only [h₃,h₄,hv,hn,Nat.zero_le s]

theorem related_full (h : Strip p k s n a b)
    (ha : a=2*i) (hb : b+1=2*(i+1))
    (hu : n=i*p+s+(v+p+2)) (hv : n=(i+1)*p+(s+2)+v) :
    Related p k n s a b i (i+1) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  have h₁ : n=i*p+(s+1)+1+(v+p) := by omega
  rw [prior,part_piece (by omega : a=0+2*i) (by omega : n=i*p+s+0+(v+p+2)),
    part_piece (by omega : b+1=0+2*(i+1)) (by omega : n=(i+1)*p+(s+2)+0+v),
    part_piece (by omega : a+1=1+2*i) h₁,part_piece (by omega : b=1+2*i) h₁]
  have hh := h.short_free ha hv
  have := h.lo
  exact full_piece (le_trans (by decide) h.width) hh (by omega)

end Patterns.Weighted.AxisFlow
