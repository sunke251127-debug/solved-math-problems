import Patterns.AxisFlowTransportPrefix

/-!
# Use all five steps at a single bounded slot

At each of the first five positions the relative increase is
at least (s+1)/N. Keeping the full fifth power will avoid
treating the two smallest widths separately.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_steps (hu : t+d ≤ N) (hN : 0 < N) (p s : ℕ) :
    (1+((s:ℝ)+1)/N)^d*boxes p (s+1) 0 t ≤ boxes p (s+1) 0 (t+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := prefix_increment (by omega : t+d+1 ≤ N) p s
    have hy : ((s:ℝ)+1)/N*boxes p (s+1) 0 (t+d) ≤
        boxes p (s+1) 0 (t+d+1)-boxes p (s+1) 0 (t+d) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (N:ℝ)]
      exact he
    rw [pow_succ',mul_assoc,show t+d.succ=t+d+1 by omega]
    apply le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    linarith only [hy]

theorem fifth_scalar (hp : 5 ≤ L) (hx : 0 ≤ x) :
    18*x*(L*x+1) ≤ L*((1+x)^5-1) := by
  have he : 18*x*(x+1/5) ≤ (1+x)^5-1 := by
    rw [← sub_nonneg]
    apply le_trans (show 0 ≤ x*(5*x+53/4)*(x-13/40)^2 by positivity)
    rw [← sub_nonneg]
    ring_nf
    positivity
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ L by linarith),
    mul_le_mul_of_nonneg_right hp hx]

end Patterns.Weighted.AxisFlow
