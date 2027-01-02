import Patterns.AxisFlowTransportDirectWide

/-!
# Removing the last endpoint of a prefix sum

A bounded part is the difference of two free prefixes. Keeping
the endpoint term in a first moment will account for the increase
due to each bounded part.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def endDrop (p : ℕ) (f : Coeffs) (t : ℕ) : ℝ := f t - hitLag p f t

theorem end_drop_boxes (p s q : ℕ) :
    endDrop p (boxes p (s+1) q) = boxes p s (q+1) := by
  funext t
  exact (boxes_cut p s q t).symm

theorem end_drop_lag (p d : ℕ) (f : Coeffs) :
    endDrop p (hitLag d f) = hitLag d (endDrop p f) := by
  funext t
  rw [endDrop,lag_twice,Nat.add_comm p d,← lag_twice]
  simp only [hitLag,endDrop]
  split <;> simp

theorem end_drop_prior (p : ℕ) (f : Coeffs) :
    endDrop p (prior f) = prior (endDrop p f) := by
  simpa only [lag_succ,lag_zero] using end_drop_lag p (0+1) f

theorem end_drop_moment (hh : ∀ t : ℕ, (t:ℝ)*f t = A*g t-B*F t) (p t : ℕ) :
    (t:ℝ)*endDrop p f t = A*endDrop p g t-B*endDrop p F t-p*hitLag p f t := by
  by_cases hp : p ≤ t
  · have he := hh (t-p)
    rw [Nat.cast_sub hp] at he
    simp only [endDrop,hitLag,if_pos hp]
    linarith only [he,hh t]
  simp only [endDrop,hitLag,if_neg hp,sub_zero,mul_zero]
  exact hh t

end Patterns.Weighted.AxisFlow
