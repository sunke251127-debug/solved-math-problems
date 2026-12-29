import Patterns.AxisFlowTransportActive

/-!
# Controlling a crossed excess without square roots

For an active pair let U and V be the cross-multiplied numerator
and denominator of the ratio of the two outer-to-central quotients.
The cost is bounded by (U−V)^2/(UV), which is unchanged by reversal.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem excess_ratio (hu : 0 < U) (hv : 0 < V) (hx : 0 ≤ X)
    (hl : A*V ≤ X*U) (hr : B*U ≤ X*V) (he : (U-V)^2 ≤ C*(U*V)) :
    A+B-2*X ≤ C*X := by
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  linarith only [mul_le_mul_of_nonneg_right hl hu.le,mul_le_mul_of_nonneg_right hr hv.le,
    mul_le_mul_of_nonneg_left he hx]

def ScoreSlice.allowance (k i : ℕ) (A B x : ℝ) (S : ScoreSlice) : Prop :=
  ((k:ℝ)+1)^2*i*(x*S.mid) ≤ A*((k:ℝ)+1)*S.prev+B*i*S.mid

variable {S T : ScoreSlice}

theorem ScoreSlice.of_excess (ht : T.Sound)
    (hh : S.excess T ≤ (((i:ℝ)-j)^2*x)*(S.mid*T.mid))
    (he : ScoreSlice.allowance k i A B x S) :
    ScoreSlice.Pays k i j A B S T := by
  unfold ScoreSlice.Pays
  unfold ScoreSlice.allowance at he
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ ((k:ℝ)+1)^2*i by positivity),
    mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg ((i:ℝ)-j)) ht.center)]

theorem ScoreSlice.Sound.forward_ratio (hs : S.Sound) (ht : T.Sound)
    (hu : 0 < S.lo*T.mid) (hv : 0 < T.lo*S.mid)
    (he : (S.lo*T.mid-T.lo*S.mid)^2 ≤ x*((S.lo*T.mid)*(T.lo*S.mid))) :
    S.excess T ≤ x*(S.mid*T.mid) := by
  unfold ScoreSlice.excess
  refine excess_ratio hu hv (mul_nonneg hs.center ht.center) ?_ ?_ he
  · linarith only [mul_le_mul_of_nonneg_left ht.diagonal (mul_nonneg hs.lower hs.center)]
  linarith only [mul_le_mul_of_nonneg_left hs.diagonal (mul_nonneg ht.lower ht.center)]

theorem ScoreSlice.Sound.reverse_ratio (hs : S.Sound) (ht : T.Sound)
    (hu : 0 < S.hi*T.mid) (hv : 0 < T.hi*S.mid)
    (he : (S.hi*T.mid-T.hi*S.mid)^2 ≤ x*((S.hi*T.mid)*(T.hi*S.mid))) :
    S.excess T ≤ x*(S.mid*T.mid) := by
  unfold ScoreSlice.excess
  rw [add_comm]
  refine excess_ratio hu hv (mul_nonneg hs.center ht.center) ?_ ?_ he
  · linarith only [mul_le_mul_of_nonneg_left ht.diagonal (mul_nonneg hs.upper hs.center)]
  linarith only [mul_le_mul_of_nonneg_left hs.diagonal (mul_nonneg ht.upper ht.center)]

end Patterns.Weighted.AxisFlow
