import Patterns.AxisFlowTransportWindowOrder

/-!
# The triangular weights in a bounded window

Summation by parts represents the difference from the endpoint
as a positive combination of the coefficients one order lower.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowRamp (d : ℕ) (f : Coeffs) (t : ℕ) : ℝ :=
  ∑ i ∈ range d, ((i:ℝ)+1)*hitLag i f t

theorem window_ramp_succ (d t : ℕ) (f : Coeffs) :
    windowRamp (d+1) f t = windowRamp d f t+((d:ℝ)+1)*hitLag d f t := by
  rw [windowRamp,windowRamp,sum_range_succ]

theorem window_peel (p s q t d : ℕ) :
    hitLag (d+1) (boxes p (s+1) q) t+hitLag d (boxes p s q) t =
      hitLag d (boxes p (s+1) q) t := by
  by_cases hd : d ≤ t
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [lag_one,lag_add,lag_add]
    have he := pile_prior (hitPower p q) s v
    simpa only [power_pile] using he
  simp [hitLag,hd,show ¬d+1 ≤ t by omega]

theorem window_ramp_sum (p s q t d : ℕ) :
    windowRamp d (boxes p s q) t =
      (∑ i ∈ range (d+1), hitLag i (boxes p (s+1) q) t)-
        ((d:ℝ)+1)*hitLag d (boxes p (s+1) q) t := by
  induction d with
  | zero => simp [windowRamp]
  | succ d ih =>
    rw [window_ramp_succ,ih,sum_range_succ _ (d+1),Nat.cast_succ]
    linarith only [congrArg (fun x : ℝ => ((d:ℝ)+1)*x) (window_peel p s q t d)]

end Patterns.Weighted.AxisFlow
