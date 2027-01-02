import Patterns.AxisFlowTransportForwardEdge

/-!
# A second-order lower bound on free prefix growth

Use the final length N as a common denominator at each step.
One summation supplies a linear lower bound and a second supplies
the quadratic term needed at the reverse support edge.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem prefix_increment (hu : t+1 ≤ N) (p s : ℕ) :
    ((s:ℝ)+1)*boxes p (s+1) 0 t ≤
      (N:ℝ)*(boxes p (s+1) 0 (t+1)-boxes p (s+1) 0 t) := by
  have he := boxes_bottom p (s+1) 0 t
  rw [Nat.cast_succ] at he
  have hh : (t:ℝ)+1 ≤ N := by exact_mod_cast hu
  have hl := sub_nonneg.mpr (boxes_increasing p (s+1) 0 (Nat.le_succ t))
  linarith only [he,mul_le_mul_of_nonneg_right hh hl]

theorem prefix_first (hu : t+d ≤ N) (p s : ℕ) :
    ((N:ℝ)+d*((s:ℝ)+1))*boxes p (s+1) 0 t ≤ (N:ℝ)*boxes p (s+1) 0 (t+d) := by
  have he := delay_le p (s+1) 0 t d
  rw [Nat.cast_succ] at he
  have hh : (t:ℝ)+d ≤ N := by exact_mod_cast hu
  have hl := sub_nonneg.mpr (boxes_increasing p (s+1) 0 (Nat.le_add_right t d))
  linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hh)]

theorem prefix_second (hu : t+d ≤ N) (p s : ℕ) :
    (2*(d:ℝ)*N*((s:ℝ)+1)+(d:ℝ)*(d-1:ℝ)*((s:ℝ)+1)^2)*boxes p (s+1) 0 t ≤
      2*(N:ℝ)^2*(boxes p (s+1) 0 (t+d)-boxes p (s+1) 0 t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := prefix_first (by omega : t+d ≤ N) p s
    have h2 := prefix_increment (by omega : t+d+1 ≤ N) p s
    rw [Nat.cast_succ,show t+d.succ=t+d+1 by omega]
    linarith only [ih (by omega),mul_le_mul_of_nonneg_left h1 (show 0 ≤ (s:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) N)]

end Patterns.Weighted.AxisFlow
