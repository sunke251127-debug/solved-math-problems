import Patterns.AxisFlowMoves
import Patterns.AxisFlowReturnDimer

/-!
# Refolding the rightward transfer

For a large displacement each neighbor can supply
the required tiles. The two numeric slack bounds
are left explicit for the index calculation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

theorem related_upper (h : Strip p k s n a b)
    (ha : a=q+2*(i+1)) (hb : b+1=w+3+2*j)
    (hu : n=(i+1)*p+s+q+t) (hv : n=j*p+(s+2)+(w+3)+(v+(p-4)))
    (hi : j+3 ≤ i) (ht : 51*t+26*(p-4) ≤ 25*v)
    (hn : 25*(v+(s+1)+1) ≤ 18*p*(s+1+1)) :
    Related p k n s a b (i+1) j := by
  refine Or.inr (Or.inr (Or.inl ?_))
  rcases h with ⟨hp,hk,hs,h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hl : n=i*p+(s+1)+(q+3)+(t+(p-4)) := by rw [Nat.succ_mul] at hu; omega
  have hr : n=(j+1)*p+(s+1)+w+v := by rw [Nat.succ_mul]; omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+3+2*i) hl,part_piece (by omega : b=w+2*(j+1)) hr]
  exact return_dimer hp hk (by omega) (by omega) (by omega) (by omega) (by omega) ht hn

end Patterns.Weighted.AxisFlow
