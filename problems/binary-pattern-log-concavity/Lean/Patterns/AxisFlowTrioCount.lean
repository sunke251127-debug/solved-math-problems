import Patterns.AxisFlowTrioMove

/-!
# The first two short lengths from width seven

A single square in the number of ordinary slots handles
the negative linear coefficient at the longer of the two lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length SevenMoment

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Trio

theorem edge_seven (hs : q+4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*5^2*((s-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*(4/27)*((s+5+t).choose (3+t):ℝ) := by
  have hm : 2 ≤ s := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t
  · simp only [Nat.add_zero,Nat.choose_zero_right,hit_cubic]
    rw [ha,hb,← sub_nonneg]
    push_cast
    ring_nf
    positivity
  rw [Nat.choose_one_right,show (3:ℕ)+1=4 by decide,hit_quartic]
  simp only [Nat.cast_add,Nat.cast_sub hm]
  rw [ha,hb,← sub_nonneg]
  push_cast
  apply le_trans (show 0 ≤ 5*((b:ℝ)-3/2)^2 by positivity)
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem edge_count (hd : 5 ≤ d)
    (hs : q+4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(d:ℝ)^2*((s-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*(4/27)*((s+d+t).choose (d-2+t):ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    push_cast
    exact edge_seven hs hq ht
  | succ d hd ih =>
    have hx := pivot_increment (by omega : 4 ≤ d) (by omega : 5 ≤ s) ht
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^2 by
      have : 0 < d := by omega
      positivity)
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg ((d:ℝ)+1)),
      mul_le_mul_of_nonneg_left hx (show 0 ≤ ((q:ℝ)+2)*(4/27) by positivity)]

end Trio

end Patterns.Weighted.AxisFlow
