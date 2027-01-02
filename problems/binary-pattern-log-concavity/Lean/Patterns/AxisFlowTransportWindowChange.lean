import Patterns.AxisFlowTransportWindowMass

/-!
# The loss of window share over one step

Keep the backward ratios at the two ends of the window.
At the first possible endpoint the old term is zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_change (hp : 1 ≤ p) (s q : ℕ) (hb : p-1+b=t+1) :
    (windowShare p s q t-windowShare p s q (t+1))*boxes p s (q+1) t =
      (p:ℝ)*boxes p s q b*(boxRatio p s (q+1) (t+1)-boxRatio p s q b) := by
  have hx : hitLag (p-1) (boxes p s q) (t+1) = boxes p s q b := by rw [← hb,lag_add]
  have hy : hitLag (p-1) (boxes p s q) t = prior (boxes p s q) b := by
    have he := lag_one (p-1) b (boxes p s q)
    rwa [hb,lag_succ,prior] at he
  have he := window_share_mul hp s q t
  have hh := window_share_mul hp s q (t+1)
  rw [hy] at he
  rw [hx] at hh
  have hr := box_ratio_mul hp s (q+1) (t+1)
  rw [prior] at hr
  linarith only [he,congrArg (fun y => boxRatio p s (q+1) (t+1)*y) hh,
    congrArg (fun y => (1-windowShare p s q (t+1))*y) hr,
    congrArg (fun y => (p:ℝ)*y) (box_ratio_mul hp s q b)]

end Patterns.Weighted.AxisFlow
