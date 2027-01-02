import Patterns.AxisFlowTransportFiveTest

/-!
# The constant estimate for long lengths

The bound 125/6 for the preceding ratio covers every t ≥ s+q−2.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 700000 in
theorem five_long_poly (hx : 5 ≤ X) (hl : X ≤ Y+2) :
    45*(X+1)*(X+3)*(Y+3)^2 ≤ 4*(5/6*5^2)*(Y+1)*(Y+2)*(Y+4)*(Y+5) := by
  obtain ⟨u,v,hu,hv,hx',hy'⟩ :
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ X=5+u ∧ Y=3+u+v :=
    ⟨X-5,Y+2-X,by linarith,by linarith,by ring,by ring⟩
  rw [hx',hy',← sub_nonneg]
  ring_nf
  positivity

theorem five_long_cost (hk : 4 ≤ k) (hs : k ≤ s) (hq : 1 ≤ q) (hr : q+1 ≤ k)
    (hl : s+q ≤ t+2) : FiveCost (((k:ℝ)+1)*(q+1)) (prevRate 5 s q t) t := by
  have hx : 5 ≤ (s:ℝ)+q := by exact_mod_cast (by omega : 5 ≤ s+q)
  have he := five_long_poly hx (by exact_mod_cast hl : (s:ℝ)+q ≤ t+2)
  have hm := shift_previous (le_refl 5) (hk.trans hs) q t
  push_cast at hm
  unfold FiveCost
  linarith only [he,mul_le_mul_of_nonneg_right (moment_slots hs hr) (sq_nonneg ((t:ℝ)+3)),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ ((t:ℝ)+1)*(t+2)*(t+4)*(t+5) by positivity)]

end Patterns.Weighted.AxisFlow
