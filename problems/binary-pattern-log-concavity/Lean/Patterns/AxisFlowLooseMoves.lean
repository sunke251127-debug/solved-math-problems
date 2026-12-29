import Patterns.AxisFlowLooseReturn

/-!
# A comparison without a length condition

The five possible shifts are unchanged. A factor
of sixteen on the right allows all lengths and
all widths at least six once the actual score
is sufficiently large.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

structure LooseStrip (p k s a b : ℕ) : Prop where
  width : 6 ≤ p
  score : 1000000000 ≤ k
  order : k ≤ s+1
  lo : k ≤ a+2
  hi : a ≤ k
  end_le : b ≤ k+1
  start_le : a ≤ b
  separate : b ≤ a+2

def LooseRelated (p k n s a b i j : ℕ) : Prop :=
  Moves p k i j (part p n s a i*part p n (s+2) (b+1) j/16)
    (part p n (s+1) (a+1)) (part p n (s+1) b)

theorem loose_zero (h : part p n s a i = 0 ∨ part p n (s+2) (b+1) j = 0) (k : ℕ) :
    LooseRelated p k n s a b i j := by
  apply Or.inl
  have hn := mul_nonneg (show (0:ℝ) ≤ 64 by norm_num)
    (mul_nonneg (part_nn p n (s+1) (a+1) i) (part_nn p n (s+1) b j))
  rcases h with h|h <;> simpa only [h,zero_mul,mul_zero,zero_div] using hn

theorem loose_same (h : LooseStrip p k s a b)
    (ha : a=q+2*i) (hb : b+1=w+1+2*j)
    (hu : n=i*p+s+q+(t+2)) (hv : n=j*p+(s+2)+(w+1)+v)
    (hc : (i ≤ j ∧ q+1 < 3*(w+2) ∧ v+2 ≤ t+1) ∨
          (j ≤ i ∧ q ≤ w ∧ 2*(v+2) ≤ 7*(t+1))) :
    LooseRelated p k n s a b i j := by
  apply Or.inl
  rw [part_piece ha hu,part_piece hb hv,
    part_piece (q:=q+1) (t:=t) (by omega : a+1=q+1+2*i) (by omega : n=i*p+(s+1)+(q+1)+t),
    part_piece (q:=w) (t:=v+2) (by omega : b=w+2*j) (by omega : n=j*p+(s+1)+w+(v+2))]
  rcases h with ⟨hp,hk,hs,hl,hh,he,h₁,h₂⟩
  have hm := mul_nonneg (piece_nn p s q i (t+2)) (piece_nn p (s+2) (w+1) j v)
  apply le_trans (div_le_self hm (by norm_num : (1:ℝ) ≤ 16))
  apply unchanged (by omega) (by omega)
  rcases hc with ⟨hi,hw,ht⟩|hc
  · exact .inl ⟨hw,by omega,by omega,ht⟩
  exact .inr hc

theorem loose_full (h : LooseStrip p k s a b)
    (ha : a=2*i) (hb : b+1=2*(i+1))
    (hu : n=i*p+s+(v+p+2)) (hv : n=(i+1)*p+(s+2)+v) :
    LooseRelated p k n s a b i (i+1) := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
  have h₁ : n=i*p+(s+1)+1+(v+p) := by omega
  rw [prior,part_piece (by omega : a=0+2*i) (by omega : n=i*p+s+0+(v+p+2)),
    part_piece (by omega : b+1=0+2*(i+1)) (by omega : n=(i+1)*p+(s+2)+0+v),
    part_piece (by omega : a+1=1+2*i) h₁,part_piece (by omega : b=1+2*i) h₁]
  have hh := h.lo
  have hp := h.width
  linarith only [loose_full_piece (s:=s) (t:=v) (i:=i) (by omega : 2 ≤ p) (by omega : k ≤ 2*(i+1))]

end Patterns.Weighted.AxisFlow
