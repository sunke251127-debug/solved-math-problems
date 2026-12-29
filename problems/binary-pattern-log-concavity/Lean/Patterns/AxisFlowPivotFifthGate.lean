import Patterns.AxisFlowPivotFifth
import Patterns.AxisFlowTransportOffset

/-!
# A single bounded slot at the previous hit count

At width at least five the fifth power already supplies the
factor eighteen. The upper estimate on the opposite row
has the same dependence on the offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem fifth_gate (hp : 5 ≤ p) (s t : ℕ) :
    18*((s:ℝ)+1)*((p:ℝ)*(s+1)+((t+p:ℕ):ℝ))*boxes p (s+1) 0 t ≤
      (p:ℝ)*((t+p:ℕ):ℝ)^2*boxes p s 1 (t+p) := by
  have hn : 0 < t+p := by omega
  have hh := boxes_cut p s 0 (t+p)
  rw [if_pos (by omega : p ≤ t+p),Nat.add_sub_cancel] at hh
  rw [hh]
  have hx := (five_steps (by omega : t+5 ≤ t+p) hn p s).trans
    (boxes_increasing p (s+1) 0 (show t+5 ≤ t+p by omega))
  have he := fifth_scalar (by exact_mod_cast hp : 5 ≤ (p:ℝ))
    (show 0 ≤ ((s:ℝ)+1)/((t+p:ℕ):ℝ) by positivity)
  have hy : 18*(((s:ℝ)+1)/((t+p:ℕ):ℝ))*((p:ℝ)*(((s:ℝ)+1)/((t+p:ℕ):ℝ))+1)*
      boxes p (s+1) 0 t ≤ (p:ℝ)*(boxes p (s+1) 0 (t+p)-boxes p (s+1) 0 t) := by
    linarith only [mul_le_mul_of_nonneg_right he (boxes_nn p (s+1) 0 t),
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) p)]
  have ht : 0 < ((t+p:ℕ):ℝ) := by exact_mod_cast hn
  field_simp at hy
  linarith only [hy]

theorem fifth_reverse (hp : 5 ≤ p) (hs : 1 ≤ s) (hu : 1 ≤ u) (ht : t+p ≤ v+1) :
    36*(s+1:ℝ)^2*boxes p (s+1) 0 t*boxes p (s-1) (u-1) (v+2) ≤
      2*((s:ℝ)+u)^2*(boxes p s 1 (t+p)*boxes p s u v) := by
  have hx := boxes_nn p (s+1) 0 t
  have hy := boxes_nn p s u v
  have hn : 0 < ((t+p:ℕ):ℝ) := by exact_mod_cast (show 0 < t+p by omega)
  have hl := mul_le_mul_of_nonneg_right (fifth_gate hp s t)
    (show 0 ≤ ((s:ℝ)+u)^2*boxes p s u v by positivity)
  have hr := mul_le_mul_of_nonneg_right (ceiling_at (by omega : 1 ≤ p) hs hu ht)
    (show 0 ≤ 18*((s:ℝ)+1)*boxes p (s+1) 0 t by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)*((t+p:ℕ):ℝ)^2 by
    have : 0 < p := by omega
    positivity)
  linarith only [hl,hr]

end Patterns.Weighted.AxisFlow
