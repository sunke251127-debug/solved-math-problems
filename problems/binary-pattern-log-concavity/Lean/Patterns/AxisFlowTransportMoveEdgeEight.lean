import Patterns.AxisFlowTransportMoveEdgeSeven

/-!
# The two early lengths at width 8

Expanding the two short binomial coefficients leaves only
nonnegative terms.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem move_edge_eight (hs : q+4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*6^2*((s-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*(4/5)*((s+6+t).choose (4+t):ℝ) := by
  have hm : 2 ≤ s := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t
  · simp only [Nat.add_zero,Nat.choose_zero_right,hit_quartic]
    rw [ha,hb,← sub_nonneg]
    push_cast
    ring_nf
    positivity
  rw [Nat.choose_one_right,show (4:ℕ)+1=5 by decide,hit_quintic]
  simp only [Nat.cast_add,Nat.cast_sub hm]
  rw [ha,hb,← sub_nonneg]
  push_cast
  ring_nf
  positivity

end Patterns.Weighted.AxisFlow
