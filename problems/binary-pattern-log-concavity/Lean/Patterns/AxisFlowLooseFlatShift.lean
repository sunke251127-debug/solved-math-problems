import Patterns.AxisFlowLooseSlack

/-!
# A return move with no change of slack

When the usual move cannot be used, the upper
slack is controlled by the order of the prefix.
At distance one both placement counts are forced.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_flat (h : LooseStrip 4 k s a b)
    (ha : a=q+2*(i+1)) (hb : b+1=w+3+2*j)
    (hu : n=(i+1)*4+s+q+u) (hv : n=j*4+(s+2)+(w+3)+v)
    (hi : j ≤ i) (ht : 7*u < 2*v+11) : LooseRelated 4 k n s a b (i+1) j := by
  refine Or.inr (Or.inr (Or.inl ?_))
  rcases h with ⟨_,hk,hs,h₁,h₂,h₃,h₄,h₅⟩
  have hl : n=i*4+(s+1)+(q+3)+u := by omega
  have hr : n=(j+1)*4+(s+1)+w+v := by omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+3+2*i) hl,part_piece (by omega : b=w+2*(j+1)) hr]
  apply le_trans (strip_div 4 (mul_nonneg (piece_nn _ _ _ _ _) (piece_nn _ _ _ _ _)))
  have hq : q+2 ≤ w ∨ (w=q ∧ j=i) := by
    by_cases hh : j=i <;> omega
  linarith only [flat_return (k:=k) (q:=q) (w:=w) (s:=s) (v:=v)
    (by omega) hi hq (by omega) (by omega) (by omega) u]

end Patterns.Weighted.AxisFlow
