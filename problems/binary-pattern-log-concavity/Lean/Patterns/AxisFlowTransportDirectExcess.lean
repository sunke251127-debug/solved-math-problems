import Patterns.AxisFlowTransportDirectCost

/-!
# From the two scalar tests to a mixed minor

The score rate comparison bounds the larger product. Subtracting
one copy of the middle product is legitimate by the diagonal bounds.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ScoreSlice.Sound.subtract_middle {S T : ScoreSlice} (hs : S.Sound) (ht : T.Sound)
    (hv : 0 < S.mid*T.mid) (hl : S.forward T)
    (he : S.lo*T.hi ≤ (x+1)*(S.mid*T.mid)) :
    S.excess T ≤ x*(S.mid*T.mid) := by
  have hx : 0 ≤ x := by
    unfold ScoreSlice.forward at hl
    apply le_of_mul_le_mul_right _ hv
    linarith only [hl,he]
  exact hs.direct_lower ht hv hl he (by linarith only [hx])

theorem direct_delay_bound (hp : 2 ≤ p) (hv : v+1 ≤ t+(p-2)*d) :
    (v:ℝ)+1 ≤ (t:ℝ)+((p:ℝ)-2)*d := by
  have h : (v:ℝ)+1 ≤ (t:ℝ)+((p-2:ℕ):ℝ)*d := by exact_mod_cast hv
  rw [Nat.cast_sub hp] at h
  push_cast at h
  exact h

theorem direct_scalar (hp : 2 ≤ p) (ht : t ≤ v) (hv : v+1 ≤ t+(p-2)*d)
    (hh : 16*(((p:ℝ)-2)*d-1)^2 ≤ (d:ℝ)^2*x*((t:ℝ)+1)^2) :
    16*(((v:ℝ)-t)/(t+1:ℝ))^2 ≤ (d:ℝ)^2*x := by
  have hl : (t:ℝ) ≤ v := by exact_mod_cast ht
  have he : (v:ℝ)-t ≤ ((p:ℝ)-2)*d-1 := by linarith only [direct_delay_bound hp hv]
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh,pow_le_pow_left₀ (sub_nonneg.mpr hl) he 2]

end Patterns.Weighted.AxisFlow
