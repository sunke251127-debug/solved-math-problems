import Patterns.AxisFlowTransportSmallSquare

/-!
# Forward control from the first four terms

The score scale starts at 115 for width at least 24 and score
at least four. Multiplying the lower bound by a fixed width
penalty gives the required comparison uniformly in the length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem small_scale (hp : 24 ≤ p) (hs : 4 ≤ s) : 115 ≤ boxScale p s := by
  have h₁ : (24:ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (4:ℝ) ≤ s := by exact_mod_cast hs
  unfold boxScale
  nlinarith

theorem small_floor (hp : 24 ≤ p) (hs : 4 ≤ s) (q t : ℕ) :
    1/32*boxScale p s^2*((p:ℝ)-1)^2 ≤ ((t:ℝ)+1)^2*prevRate p s q t := by
  have h := small_scalar (by linarith only [Nat.cast_nonneg (α:=ℝ) t] : 1 ≤ (t:ℝ)+1)
    (small_scale hp hs)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ((p:ℝ)-1)),
    mul_le_mul_of_nonneg_left (small_rows hp hs q t) (sq_nonneg ((t:ℝ)+1))]

theorem small_forward (hp : 24 ≤ p) (hs : k ≤ s) (hk : 4 ≤ k) (ha : 0 ≤ A)
    (he : 512 ≤ A*((p:ℝ)-1)^2) :
    ForwardCertificate p k s A 0 := by
  intro q m t _ hq hm
  apply forward_by_length (by omega : 1 ≤ p) ha hq hm
  have hl := mul_le_mul_of_nonneg_left (small_floor hp (hk.trans hs) q t) ha
  linarith only [hl,mul_le_mul_of_nonneg_right he (sq_nonneg (boxScale p s)),
    box_scale_mono hs p]

end Patterns.Weighted.AxisFlow
