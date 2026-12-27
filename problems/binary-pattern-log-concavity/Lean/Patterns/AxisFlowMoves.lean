import Patterns.AxisFlowParts

/-!
# Five allowed changes of dimer indices

The two shifted factors in each alternative are
always taken in the same central rows. A missing
predecessor is zero. The last two alternatives
reduce the total number of dimers by one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow

variable {p k s n a b i j q w u v t d r : ℕ} {z : ℝ}

def Moves (p k i j : ℕ) (A : ℝ) (f g : ℕ → ℝ) : Prop :=
  A ≤ 64*(f i*g j) ∨
  A ≤ 25*(f (i+1)*prior g j) ∨
  A ≤ 85*(prior f i*g (j+1)) ∨
  5*((k:ℝ)*p)^2*A ≤ 9*(f i*prior g j) ∨
  10*((k:ℝ)*p)^2*A ≤ prior f i*g j

def Related (p k n s a b i j : ℕ) : Prop :=
  Moves p k i j (part p n s a i*part p n (s+2) (b+1) j)
    (part p n (s+1) (a+1)) (part p n (s+1) b)

theorem related_zero (h : part p n s a i = 0 ∨ part p n (s+2) (b+1) j = 0) (k : ℕ) :
    Related p k n s a b i j := by
  apply Or.inl
  have hn := mul_nonneg (show (0:ℝ) ≤ 64 by norm_num)
    (mul_nonneg (part_nn p n (s+1) (a+1) i) (part_nn p n (s+1) b j))
  rcases h with h|h <;> simpa only [h,zero_mul,mul_zero] using hn

theorem related_same (h : Strip p k s n a b)
    (ha : a=q+2*i) (hb : b+1=w+1+2*j)
    (hu : n=i*p+s+q+(t+2)) (hv : n=j*p+(s+2)+(w+1)+v)
    (hc : (i ≤ j ∧ q+1 < 3*(w+2) ∧ v+2 ≤ t+1) ∨
          (j ≤ i ∧ q ≤ w ∧ 2*(v+2) ≤ 7*(t+1))) :
    Related p k n s a b i j := by
  apply Or.inl
  rw [part_piece ha hu,part_piece hb hv,
    part_piece (q:=q+1) (t:=t) (by omega : a+1=q+1+2*i) (by omega : n=i*p+(s+1)+(q+1)+t),
    part_piece (q:=w) (t:=v+2) (by omega : b=w+2*j) (by omega : n=j*p+(s+1)+w+(v+2))]
  rcases h with ⟨hp,hk,hs,hl,hh,he,h₁,h₂,hn⟩
  apply unchanged (by omega) (by omega)
  rcases hc with ⟨hi,hw,ht⟩|hc
  · exact .inl ⟨hw,by omega,by omega,ht⟩
  exact .inr hc

end Patterns.Weighted.AxisFlow
