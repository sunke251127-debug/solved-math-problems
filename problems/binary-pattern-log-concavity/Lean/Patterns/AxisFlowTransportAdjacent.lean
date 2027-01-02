import Patterns.AxisFlowTransportDistortion

/-!
# Exact identities at adjacent scores

The central, lower and upper counts use different binomial multiplicities.
Keep these factors visible and clear the positive box denominator first.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_mul (hp : 1 ≤ p) (s q t : ℕ) :
    scoreRate p s q t*boxes p (s+1) (q+1) t = boxes p s q (t+2) := by
  rw [scoreRate,div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne']

theorem raw_lo_rate (hp : 2 ≤ p) (hs : 1 ≤ s) (hi : 2*i+1 ≤ r)
    (hn : n = sliceStart p s r i a + t) :
    ((r-i:ℕ):ℝ)*(rawSlice p s n r i a).lo =
      ((r-2*i:ℕ):ℝ)*scoreRate p (s-1) (r-2*i-1) t*(rawSlice p s n r i a).mid := by
  have hq : 1 ≤ r-2*i := by omega
  have he := score_rate_mul (show 1 ≤ p by omega) (s-1) (r-2*i-1) t
  rw [Nat.sub_add_cancel hs,Nat.sub_add_cancel hq] at he
  have hh : ((r-i:ℕ):ℝ)*((r-i-1).choose i:ℝ) =
      ((r-2*i:ℕ):ℝ)*((r-i).choose i:ℝ) := by
    rw [show r-i=r-2*i+i by omega,Nat.cast_add,add_comm _ (i:ℝ)]
    exact choose_down hq i
  rw [raw_lo_at hp hs hi (by omega : n+2=sliceStart p s r i a+(t+2)),
    raw_mid_at hp (by omega : 2*i ≤ r) hn,
    ← mul_assoc,hh]
  conv_lhs => rw [← he]
  ring

end Patterns.Weighted.AxisFlow
