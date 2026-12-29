import Patterns.AxisFlowTransportCertificate

/-!
# Convexity with the sequence extended by zero

Each forward step is paid for by the new prefix summand.
That summand dominates the corresponding one in the reverse direction,
even when the backward argument passes the start of the support.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem lag_pile_step (f : Coeffs) (s t e : ℕ) :
    hitLag (e+1) (hitPile f (s+1)) t+hitLag e (hitPile f s) t =
      hitLag e (hitPile f (s+1)) t := by
  have hh : hitLag (e+1) (hitPile f (s+1)) =
      hitLag e (prior (hitPile f (s+1))) := by
    rw [← lag_twice,lag_succ,lag_zero]
  rw [hh]
  unfold hitLag
  split
  · exact pile_prior f s _
  rw [add_zero]

theorem HitBase.pile_pair (hf : HitBase f) (s t e : ℕ) :
    2*hitPile f (s+2) t ≤ hitPile f (s+2) (t+e)+hitLag e (hitPile f (s+2)) t := by
  induction e with
  | zero => simp only [lag_zero,Nat.add_zero,two_mul,le_refl]
  | succ e ih =>
    have hh := lag_pile_step f (s+1) t e
    have he := pile_prior f (s+1) (t+e+1)
    rw [prior] at he
    have hm : hitLag e (hitPile f (s+1)) t ≤ hitPile f (s+1) (t+e+1) := by
      rw [hitLag]
      split
      · exact hf.pile_mono s (by omega)
      exact (hf.pile _ _).le
    rw [show t+e.succ=t+e+1 by omega]
    linarith only [ih,hh,he,hm]

end Patterns.Weighted.AxisFlow
