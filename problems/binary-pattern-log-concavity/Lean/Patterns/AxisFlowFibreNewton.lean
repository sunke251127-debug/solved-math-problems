import Patterns.AxisFlowFibreSeries

/-!
# A Newton inequality in binomial degree at width two

The polynomial argument only depends on nonnegative activity.
The integer t measures the difference between the order of
the Newton certificate and the current degree.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Polynomial

variable {Z : ℝ} {m : Model Z} {s n r t k i : ℕ} {e : Bool}

local infixr:67 " ⊛ " => convolve

namespace Fibre

theorem certificate (he : m.boundary=(e.toNat:ℝ)) (hn : 2*r ≤ n) :
    Powers 1 1 0 ((n-2*r+3*(r+e.toNat)/2:ℕ):ℝ) (fixed m n r) := by
  rw [show fixed m n r=((1+X)^(n-2*r)*(law m e).G r).coeff by
    funext s; exact fixed_coeff he _ _ hn]
  exact (Four.Good.binomial _).mul ((law m e).good_G _)

theorem newton (he : m.boundary=(e.toNat:ℝ)) (hn : 2*r ≤ n)
    (hcap : n-2*r+3*(r+e.toNat)/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 0 < fixed m n r s) :
    fixed m n r (s-1)*fixed m n r (s+1)*((s:ℝ)+1)*((t:ℝ)+1) ≤
      fixed m n r s^2*s*t := by
  rcases (fixed_nn m n r (s-1)).eq_or_lt with hl|hl
  · rw [← hl]
    simp only [zero_mul]
    positivity
  have hv := (certificate he hn).step (s-1) hl (by rwa [Nat.sub_add_cancel hs])
  rw [Nat.sub_add_cancel hs,show s-1+2=s+1 by omega,hcap,Nat.cast_add,
    Nat.cast_sub hs,Nat.cast_one,Real.rpow_one,Real.rpow_one,
    show (s:ℝ)-1+0+2=s+1 by ring,show (s:ℝ)+t-(s-1)=t+1 by ring] at hv
  field_simp at hv
  linarith only [hv]

end Fibre

end Patterns.Weighted.AxisFlow
