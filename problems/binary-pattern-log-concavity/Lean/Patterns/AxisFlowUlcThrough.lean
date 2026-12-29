import Patterns.AxisFlowUlcRows

/-!
# The fixed-score comparison leaves only the paired estimate

There is no minimum score for the central ultra-log-concavity
statement. The remaining hypothesis for the first window involves
only the two neighboring scores and the central coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_adjacent (h : HitULC r f) (hi : 1 ≤ i) :
    ((i:ℝ)+1)*((r:ℝ)-i+1)*(f (i-1)*f (i+1)) ≤
      (i:ℝ)*((r:ℝ)-i)*f i^2 := by
  have he := h i (i+1) (by omega)
  rw [hit_rest_prior,hit_rest_prior,hit_prior_at f hi,prior,hitMark,hitMark,Nat.cast_succ] at he
  linarith only [he]

theorem first_pair_test (hz : 0 ≤ z)
    (ht : ∀ c : Center, 4 ≤ c.p → AxisBand.past c.p z → 4 ≤ c.k → c.k < 10^160 →
      c.three → 2*c.k+c.p ≤ c.n+4 → (LongWord c → z < 3*(c.p:ℝ)) →
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A*z+B/4 ≤ (4*z-2)/3 ∧
          HitPairs c.k A B (hitCoeff c (c.k-1)) (hitCoeff c c.k) (hitCoeff c (c.k+1))) :
    z ∈ valid 1 1 := by
  apply first_hit_test hz
  intro c hp he hk hu hc hn hl
  exact ⟨hit_ulc (by omega : 2 ≤ c.p),ht c hp he hk hu hc hn hl⟩

end Patterns.Weighted.AxisFlow
