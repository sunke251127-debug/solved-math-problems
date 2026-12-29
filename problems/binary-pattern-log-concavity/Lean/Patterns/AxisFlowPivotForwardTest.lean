import Patterns.AxisFlowPivotScaledAhead

/-!
# A scalar test for the last direction

The quantified inequality only uses the score, the free order, the
number of unused slots and hits, and a residual length. The common
mean bound varies over a closed interval of length one. The bound
on the forward product includes the gain at short lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def FiveForward : Prop :=
  ∀ k s q i j t : ℕ, ∀ L : ℝ,
    4 ≤ k → k ≤ s → s ≤ k+1 → 1 ≤ q → k ≤ q+2*i+1 → q+2*i ≤ k+1 → j < i →
    2*(t:ℝ)+3*(i-j:ℕ) ≤ 2*L → 2*L ≤ 2*(t:ℝ)+3*(i-j:ℕ)+2 →
    let Y := fiveScaled s q t (i-j)
    1 ≤ Y → (1+fiveFee L)*(Y-1)^2 ≤ fiveLimit k s q (q+i) t i j L*Y

theorem PairFrame.five_pay_forward (F : PairFrame 5 k s r w i j)
    (H : FiveForward) (ht : n=sliceStart 5 s r i a+t) (hv : n=sliceStart 5 s w j a+v)
    (hm : (t:ℝ)+v ≤ 2*L)
    (hl : 2*(t:ℝ)+3*(i-j:ℕ) ≤ 2*L) (hu : 2*L ≤ 2*(t:ℝ)+3*(i-j:ℕ)+2) :
    let S := raisedRaw 5 s n r i a
    let T := raisedRaw 5 s n w j a
    S.mid*T.mid < S.lo*T.hi → S.hi*T.lo ≤ S.lo*T.hi →
    S.Balanced k i j L T := by
  intro S T hf hh
  have hp : S.forward T := hf
  obtain ⟨hr,_,_,hn⟩ := F.raised_forward_range hp
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hn
  have he := F.five_scaled hr ht (by omega : n=sliceStart 5 s w j a+(b+2))
  have hx : 1 ≤ fiveScaled s (r-2*i) t (i-j) := by
    apply le_of_mul_le_mul_right _ (F.raised_middle hp ht)
    rw [one_mul]
    exact hf.le.trans he
  have h₁ := F.left
  have h₂ := F.left_le
  have hc := H k s (r-2*i) i j t L F.score F.free F.free_le
    (by omega) (by omega) (by omega) F.lt hl hu hx
  rw [show r-2*i+i=r-i by omega] at hc
  exact F.five_pay_ratio (by omega) ht hv hm (zero_lt_one.trans_le hx) hc he (hh.trans he)

end Patterns.Weighted.AxisFlow
