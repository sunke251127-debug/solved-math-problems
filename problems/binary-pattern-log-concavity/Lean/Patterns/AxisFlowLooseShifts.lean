import Patterns.AxisFlowLooseMoves

/-!
# The three shifts with ordinary tiles

The placement inequalities are independent of
length. Use the slack variables only in the
choice between moving and removing a dimer.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_lower (h : LooseStrip p k s a b)
    (ha : a=q+1+2*i) (hb : b+1=w+2*(j+1))
    (hu : n=i*p+s+(q+1)+(t+p)) (hv : n=(j+1)*p+(s+2)+w+v)
    (hi : i ≤ j) (ht : v ≤ t) (hd : (j-i)*(p-2) ≤ t)
    (hw : w=0 ∨ 3*(w+1) ≤ q+2) :
    LooseRelated p k n s a b i (j+1) := by
  refine Or.inr (Or.inl ?_)
  have hl : n=(i+1)*p+(s+1)+q+t := by rw [Nat.succ_mul]; omega
  have hr : n=j*p+(s+1)+(w+1)+(v+p) := by rw [Nat.succ_mul] at hv; omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+2*(i+1)) hl,part_piece (by omega : b=w+1+2*j) hr]
  rcases h with ⟨hp,hk,hs,h₁,h₂,h₃,h₄,h₅⟩
  apply le_trans (strip_div p (mul_nonneg (piece_nn _ _ _ _ _) (piece_nn _ _ _ _ _)))
  linarith only [loose_transfer hp hi ht (by omega : q ≤ s+3) hd
    (by omega : w ≤ q) (by omega : q ≤ 3*(j-i))]

theorem loose_upper (h : LooseStrip p k s a b) (hw : 5 ≤ p)
    (ha : a=q+2*(i+1)) (hb : b+1=w+3+2*j)
    (hu : n=(i+1)*p+s+q+t) (hv : n=j*p+(s+2)+(w+3)+(v+(p-4)))
    (hi : j+3 ≤ i) (ht : 51*t+26*(p-4) ≤ 25*v)
    (hn : 25*(v+(s+1)+1) ≤ 18*p*(s+1+1)) :
    LooseRelated p k n s a b (i+1) j := by
  refine Or.inr (Or.inr (Or.inl ?_))
  rcases h with ⟨hp,hk,hs,h₁,h₂,h₃,h₄,h₅⟩
  have hl : n=i*p+(s+1)+(q+3)+(t+(p-4)) := by rw [Nat.succ_mul] at hu; omega
  have hr : n=(j+1)*p+(s+1)+w+v := by rw [Nat.succ_mul]; omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+3+2*i) hl,part_piece (by omega : b=w+2*(j+1)) hr]
  apply le_trans (strip_div p (mul_nonneg (piece_nn _ _ _ _ _) (piece_nn _ _ _ _ _)))
  linarith only [loose_return (k:=k) (q:=q) (i:=i) (j:=j) (w:=w) hw (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) ht hn]

theorem loose_delete (h : LooseStrip p k s a b) (hw : 5 ≤ p)
    (ha : a=q+2*(i+1)) (hb : b+1=w+1+2*j)
    (hu : n=(i+1)*p+s+q+t) (hv : n=j*p+(s+2)+(w+1)+v)
    (hi : j ≤ i) (ht : 5*(t+(p-4)) ≤ 11*p) (he : v+2 ≤ 5*p) :
    LooseRelated p k n s a b (i+1) j := by
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  rcases h with ⟨hp,hk,hs,h₁,h₂,h₃,h₄,h₅⟩
  have hl : n=i*p+(s+1)+(q+3)+(t+(p-4)) := by rw [Nat.succ_mul] at hu; omega
  have hr : n=j*p+(s+1)+w+(v+2) := by omega
  rw [prior,part_piece ha hu,part_piece hb hv,
    part_piece (by omega : a+1=q+3+2*i) hl,part_piece (by omega : b=w+2*j) hr]
  have hn := mul_nonneg (piece_nn p (s+1) (q+3) i (t+(p-4))) (piece_nn p (s+1) w j (v+2))
  rcases hw.eq_or_lt with hf|hf
  · rw [stripCost,if_pos hf.symm]
    linarith only [five_drop (q:=q) (w:=w) (j:=j) hf.symm hs ht he (by omega) (by omega) i]
  rw [stripCost,if_neg (by omega : p ≠ 5)]
  linarith only [loose_drop (q:=q) (w:=w) (j:=j) hf hk hs ht he (by omega) (by omega) i,hn]

end Patterns.Weighted.AxisFlow
