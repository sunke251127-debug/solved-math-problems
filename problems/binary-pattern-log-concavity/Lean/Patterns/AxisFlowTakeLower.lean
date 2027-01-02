import Patterns.AxisFlowMoves
import Patterns.AxisFlowDropDimer

/-!
# Refolding the removal of a lower dimer

The upper neighbor keeps its dimer count and gives
up a single ordinary tile. Both resulting terms are
central coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem related_drop (h : Strip p k s n a b)
    (ha : a=q+2*(i+1)) (hb : b+1=w+1+2*j)
    (hu : n=(i+1)*p+s+q+t) (hv : n=j*p+(s+2)+(w+1)+v)
    (hi : j ≤ i) (ht : 5*(t+(p-4)) ≤ 11*p) (he : v+2 ≤ 5*p) :
    Related p k n s a b (i+1) j := by
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  rcases h with ⟨hp,hk,hs,h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hl : n=i*p+(s+1)+(q+3)+(t+(p-4)) := by rw [Nat.succ_mul] at hu; omega
  have hr : n=j*p+(s+1)+w+(v+2) := by omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+3+2*i) hl,part_piece (by omega : b=w+2*j) hr]
  exact drop_dimer hp hk hs ht he (by omega) (by omega) i

end Patterns.Weighted.AxisFlow
