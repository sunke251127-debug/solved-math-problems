import Patterns.AxisFlowMoves
import Patterns.AxisFlowTransfer

/-!
# Refolding the leftward transfer into the center rows

The new ordinary counts are q and w+1.
The index j already names the smaller dimer
count on the right.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem related_lower (h : Strip p k s n a b)
    (ha : a=q+1+2*i) (hb : b+1=w+2*(j+1))
    (hu : n=i*p+s+(q+1)+(t+p)) (hv : n=(j+1)*p+(s+2)+w+v)
    (hi : i ≤ j) (ht : v ≤ t) (hd : (j-i)*(p-2) ≤ t)
    (hw : w=0 ∨ 3*(w+1) ≤ q+2) :
    Related p k n s a b i (j+1) := by
  refine Or.inr (Or.inl ?_)
  have hl : n=(i+1)*p+(s+1)+q+t := by rw [Nat.succ_mul]; omega
  have hr : n=j*p+(s+1)+(w+1)+(v+p) := by rw [Nat.succ_mul] at hv; omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+2*(i+1)) hl,part_piece (by omega : b=w+1+2*j) hr]
  rcases h with ⟨hp,hk,hs,h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact transfer hp hi ht (by omega) hd (by omega)

end Patterns.Weighted.AxisFlow
