import Patterns.AxisFlowTransportWindowPriceStep

/-!
# A difference identity for the price

At consecutive lengths, multiply by the earlier bounded
coefficient. The relative change depends on a difference of
backward ratios at distance p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem window_price_change (hp : 1 ≤ p) (s q : ℕ) (hb : p+b=t+1) :
    (windowPrice p s q (t+1)-windowPrice p s q t)*boxes p s (q+1) t =
      windowPrice p s q (t+1)*(boxRatio p (s+1) q (t+1)-boxRatio p (s+1) q b)*
        boxes p (s+1) q b := by
  have h₁ : boxes p s (q+1) t = boxes p (s+1) q t-prior (boxes p (s+1) q) b := by
    have he := lag_one p b (boxes p (s+1) q)
    rw [hb,lag_succ,prior] at he
    rw [window_cut,he]
  have h₂ := window_price_mul hp s q (t+1)
  rw [window_cut,show hitLag p (boxes p (s+1) q) (t+1) = boxes p (s+1) q b by
    rw [← hb,lag_add]] at h₂
  have h₃ := box_ratio_mul hp (s+1) q (t+1)
  rw [prior] at h₃
  linarith only [window_price_mul hp s q t,
    congrArg (fun y => windowPrice p s q (t+1)*y) h₁,
    congrArg (fun y => boxRatio p (s+1) q (t+1)*y) h₂,
    congrArg (fun y => (windowPrice p s q (t+1)-1)*y) h₃,
    congrArg (fun y => windowPrice p s q (t+1)*y) (box_ratio_mul hp (s+1) q b)]

end Patterns.Weighted.AxisFlow
