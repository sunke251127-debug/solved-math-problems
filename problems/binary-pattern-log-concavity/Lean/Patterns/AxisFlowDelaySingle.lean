import Patterns.AxisFlowDelayGate

/-!
# Boundary budget for adjacent hit counts

Use the smaller score before bounding the length ratio.
The dependence on the free slot count cancels one denominator.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem adjacent (hk : k+1 ≤ 2*i+1) (hd : i=j+1) (hu : u ≤ 2)
    (hs : 4 ≤ s) (hh : k ≤ s) :
    ((k:ℝ)+1)*u*(2*((s:ℝ)+u)^2) ≤
      (32/3)*((j:ℝ)+u)*(s+1:ℝ)^2 := by
  have ha : (k:ℝ)+2 ≤ 2*j+4 := by exact_mod_cast (show k+2 ≤ 2*j+4 by omega)
  have hb : (u:ℝ) ≤ 2 := by exact_mod_cast hu
  have hc : 4 ≤ (s:ℝ) := by exact_mod_cast hs
  have hm : (s:ℝ)+u ≤ 6/5*(s+1) := by linarith
  have hl : ((k:ℝ)+2)*u ≤ 4*((j:ℝ)+u) := by
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) u),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) j)]
  have hw : ((k:ℝ)+1)*u*((s:ℝ)+u) ≤ 4*((j:ℝ)+u)*((s:ℝ)+1) := by
    have hx : (k:ℝ)+1 ≤ s+1 := by exact_mod_cast (show k+1 ≤ s+1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (s:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) u),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ ((k:ℝ)+1)*u by positivity)]
  linarith only [mul_le_mul hw hm (by positivity) (by positivity),
    mul_nonneg (show 0 ≤ (j:ℝ)+u by positivity) (sq_nonneg ((s:ℝ)+1))]

theorem several (hs : 4 ≤ s) (hd : 2 ≤ d) (hu : u ≤ 2*d) (hw : u ≤ s+1) :
    2*((s:ℝ)+u)^2 ≤ 8/3*(d:ℝ)*(s+1:ℝ)^2 := by
  have hy : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hx : (u:ℝ) ≤ s+1 := by exact_mod_cast hw
  rcases hd.eq_or_lt with h|h
  · subst d
    have hn : (u:ℝ) ≤ 4 := by exact_mod_cast (show u ≤ 4 by omega)
    have hh : (s:ℝ)+u ≤ 8/5*(s+1) := by linarith
    push_cast
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg ((s:ℝ)+1)]
  have hn : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have hh : (s:ℝ)+u ≤ 2*(s+1) := by linarith
  linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg ((s:ℝ)+1),
    mul_le_mul_of_nonneg_right hn (sq_nonneg ((s:ℝ)+1))]

end SlotDelay

end Patterns.Weighted.AxisFlow
