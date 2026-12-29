import Patterns.AxisFlowTransportSeventh

/-!
# The two forward lengths at width seven and above

The two adjacent binomial orders differ by one. A single
multiplicative identity therefore gives the later edge from
the earlier comparison.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem edge_increment (hd : 5 ≤ d) (s : ℕ) :
    ((d:ℝ)-1)*((s+d+1).choose (d-2+1):ℝ) =
      ((s:ℝ)+d+1)*((s+d).choose (d-2):ℝ) := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (s+d) (d-2))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ d)] at he
  push_cast at he
  linarith only [he]

theorem edge_long_count (hd : 5 ≤ d) (hs : 5 ≤ s) (ht : t ≤ 1)
    (ha : 0 ≤ A) (he : EdgeRate (d+2) A) :
    (d:ℝ)^2*((s-2+t).choose t:ℝ) ≤ A*((s+d+t).choose (d-2+t):ℝ) := by
  have hh := edge_long_base hd hs ha he
  have hl : (5:ℝ) ≤ d := by exact_mod_cast hd
  rcases (by omega : t=0 ∨ t=1) with h|h
  · subst t
    simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one]
    linarith only [hh,mul_le_mul_of_nonneg_left hl (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  subst t
  rw [Nat.choose_one_right,Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ s)]
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)-1 by linarith)
  have hx : 0 ≤ A*((s+d).choose (d-2):ℝ) := by positivity
  have hy : 0 ≤ (s:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ s by omega))
  linarith only [mul_le_mul_of_nonneg_right hh hy,
    congrArg (fun x : ℝ => A*x) (edge_increment hd s),
    mul_nonneg (show 0 ≤ (d:ℝ)+2 by positivity) hx]

end Patterns.Weighted.AxisFlow
