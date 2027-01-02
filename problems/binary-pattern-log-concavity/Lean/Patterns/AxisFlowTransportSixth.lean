import Patterns.AxisFlowTransportLarge

/-!
# The sixth binomial coefficient at width seven

For the second range a single retained term suffices. We separate the
four rising length factors from the binomial and falling factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_sixth (n : ℕ) :
    (n.choose 6:ℝ) =
      (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)*(n-4:ℝ)*(n-5:ℝ)/720 := by
  rw [hit_choose_step n 5,hit_quintic]
  push_cast
  ring

theorem sixth_width (hp : 7 ≤ p) : 27/5000*((p:ℝ)-1)^4 ≤ (p.choose 6:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [hit_sixth,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem sixth_order (hs : 75 ≤ s) :
    5/6*((s:ℝ)+1)^4 ≤ (s:ℝ)*(s-1:ℝ)*(s-2:ℝ)*(s-3:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem sixth_coefficient (hp : 7 ≤ p) (hs : 75 ≤ s) :
    9/2000*boxScale p s^4 ≤ (p.choose 6:ℝ)*((s:ℝ)*(s-1:ℝ)*(s-2:ℝ)*(s-3:ℝ)) := by
  unfold boxScale
  rw [mul_pow]
  linarith only [mul_le_mul (sixth_width hp) (sixth_order hs) (by positivity) (by positivity)]

end Patterns.Weighted.AxisFlow
