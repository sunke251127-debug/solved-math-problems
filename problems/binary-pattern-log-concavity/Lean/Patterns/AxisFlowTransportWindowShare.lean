import Patterns.AxisFlowTransportRatioPeel

/-!
# The part of a window left after its last term

Compare the window with p copies of the term at delay p−1.
The share is defined using the other bounded parts, so it is
also available when extending a list with no bounded parts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def windowShare (p s q t : ℕ) : ℝ :=
  1-(p:ℝ)*hitLag (p-1) (boxes p s q) t/boxes p s (q+1) t

theorem window_share_mul (hp : 1 ≤ p) (s q t : ℕ) :
    windowShare p s q t*boxes p s (q+1) t =
      boxes p s (q+1) t-(p:ℝ)*hitLag (p-1) (boxes p s q) t := by
  rw [windowShare,sub_mul,one_mul,div_mul_cancel₀ _ (boxes_pos hp _ _ _).ne']

theorem window_share_le (p s q t : ℕ) : windowShare p s q t ≤ 1 := by
  rw [windowShare]
  exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (lag_nn (boxes_nn _ _ _) _ _)) (boxes_nn _ _ _ _))

theorem window_order (hp : 1 ≤ p) (s q : ℕ) :
    Precedes (boxes p s (q+1)) (hitLag (p-1) (boxes p s q)) := by
  have he : Precedes (gate p) (hitLag (p-1) Conv.point) := by
    intro i j hij
    by_cases h : p-1 ≤ i
    · by_cases hj : j=i
      · rw [hj]
      rw [show gate p j = 0 by simp [gate,show ¬j < p by omega],zero_mul]
      exact mul_nonneg (gate_nn _ _) (lag_nn (by intro t; unfold Conv.point; split <;> norm_num) _ _)
    rw [show hitLag (p-1) Conv.point i = 0 by simp [hitLag,h],mul_zero]
    exact mul_nonneg (gate_nn _ _) (lag_nn (by intro t; unfold Conv.point; split <;> norm_num) _ _)
  have hh := (boxes_base hp s q).keep he
  rw [lag_left,Length.comm Conv.point,convolve_point] at hh
  exact hh

end Patterns.Weighted.AxisFlow
