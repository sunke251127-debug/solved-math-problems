import Patterns.AxisFlowPivotMove
import Patterns.AxisFlowTransportMoveRate

/-!
# Iteration at fixed free capacity

The two bounded slots added at each step fit inside the
original free capacity. The factor from scaling has already
been absorbed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace WindowSlope

theorem once (hp : 5 ≤ p) (hs : 4 ≤ s) (hq : q+2 ≤ s) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*scoreRate p s q t ≤
      (((t+(p-2):ℕ):ℝ)+1)*(((t+(p-2):ℕ):ℝ)+2)*scoreRate p s (q+2) (t+(p-2)) := by
  rcases le_or_gt 7 p with hw|hw
  · simpa only [Nat.add_sub_cancel] using
      move hw (by omega : 4 ≤ s+1) (by omega : q+3 ≤ s+1) t
  simpa only [Nat.add_sub_cancel] using
    score_rate_pair_move hp (by omega) (by omega : 4 ≤ s+1) (by omega : q+2 ≤ s+1) t

theorem iterate (hp : 5 ≤ p) (hs : 4 ≤ s) (hq : q+2*d ≤ s) (t : ℕ) :
    ((t:ℝ)+1)*(t+2)*scoreRate p s q t ≤
      (((t+(p-2)*d:ℕ):ℝ)+1)*(((t+(p-2)*d:ℕ):ℝ)+2)*
        scoreRate p s (q+2*d) (t+(p-2)*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ 2,Nat.mul_succ (p-2),← Nat.add_assoc t,← Nat.add_assoc q]
    exact (ih (by omega)).trans (once hp hs (by omega : q+2*d+2 ≤ s) _)

theorem factor (hp : 5 ≤ p) (hs : 4 ≤ s)
    (hq : q+2*d ≤ s) (hw : q+2*d ≤ u) (hv : v ≤ t+(p-2)*d) :
    scoreRate p s q t ≤ moveFactor t (((p:ℝ)-2)*d)*scoreRate p s u v := by
  have hp' : 1 ≤ p := by omega
  have he := iterate hp hs hq t
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ p)] at he
  push_cast at he
  have h₁ := score_rate_falls hp' s (q+2*d) hv
  have h₂ := score_rate_gates hp' s (q+2*d) (u-(q+2*d)) v
  rw [Nat.add_sub_of_le hw] at h₂
  have hh : 0 ≤ (p:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ p))
  rw [moveFactor,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity))

end WindowSlope

end Patterns.Weighted.AxisFlow
