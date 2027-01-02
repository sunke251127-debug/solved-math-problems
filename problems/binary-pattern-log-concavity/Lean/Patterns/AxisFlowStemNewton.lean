import Patterns.AxisFlowStemKernel

/-!
# A Newton inequality for every nonnegative weight

The order includes the possible extra vertex at the boundary.
No upper bound on the activity enters the proof.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial Finset Conv

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem certificate (he : m.boundary=(e.toNat:ℝ)) (hn : r ≤ n) :
    Powers 1 1 0 ((n-r+(r+e.toNat)/2:ℕ):ℝ) (fixed m n r) := by
  rw [show fixed m n r=((1+X)^(n-r)*factor m.z e r).coeff by
    funext s; exact fixed_coeff he _ _ hn]
  exact (Four.Good.binomial _).mul (factor_good m.hz e _)

theorem newton (he : m.boundary=(e.toNat:ℝ)) (hn : r ≤ n)
    (hcap : n-r+(r+e.toNat)/2=s+t) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : 0 < fixed m n r s) :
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

end Stem

end Patterns.Weighted.AxisFlow
