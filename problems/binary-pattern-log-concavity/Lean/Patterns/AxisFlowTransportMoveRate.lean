import Patterns.AxisFlowTransportMoveScale

/-!
# Iteration with the two length factors

Increase the bounded count by two at each displacement and
use cancellation of all intermediate length factors.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem score_rate_pair_moves (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s)
    (hq : q+2*d ≤ s) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*scoreRate p (s-1) q t ≤
      (((t+(p-2)*d:ℕ):ℝ)+1)*(((t+(p-2)*d:ℕ):ℝ)+2)*
        scoreRate p (s-1) (q+2*d) (t+(p-2)*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ 2,Nat.mul_succ (p-2),← Nat.add_assoc t,← Nat.add_assoc q]
    exact (ih (by omega)).trans (score_rate_pair_move hp hu hs (by omega : q+2*d+2 ≤ s) _)

theorem score_rate_move_factor (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s)
    (hq : q+2*d ≤ s) (hw : q+2*d ≤ u+1) (hv : v ≤ t+(p-2)*d) :
    scoreRate p (s-1) q t ≤ moveFactor t (((p:ℝ)-2)*d)*scoreRate p s u v := by
  have hp' : 1 ≤ p := by omega
  have he := score_rate_pair_moves hp hu hs hq t
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ p)] at he
  push_cast at he
  have h₁ := score_rate_falls hp' (s-1) (q+2*d) hv
  have h₂ := score_rate_gates hp' (s-1) (q+2*d) (u+1-(q+2*d)) v
  rw [Nat.add_sub_of_le hw] at h₂
  have h₃ := score_rate_free hp' (s-1) u 1 v
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h₃
  have hh : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p))
  rw [moveFactor,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans h₃)) (by positivity))

end Patterns.Weighted.AxisFlow
