import Patterns.AxisFlowTransportReverseBoxes

/-!
# The slot and free-index factors on the reverse edge

When the hit distance is one or two, use the bound on the number
of remaining sites in terms of that distance. At all other distances
the bound in terms of s suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem reverse_scale (hs : 4 ≤ s) (hd : 1 ≤ d) (hu : u ≤ 2*d) (hw : u ≤ s+1) :
    2*((s:ℝ)+u)^2 ≤ 3*(d:ℝ)*(s+1:ℝ)^2 := by
  have hy : (4:ℝ) ≤ s := by exact_mod_cast hs
  have hx : (u:ℝ) ≤ s+1 := by exact_mod_cast hw
  rcases (show d=1 ∨ d=2 ∨ 3 ≤ d by omega) with h|h|h
  · subst d
    have hn : (u:ℝ) ≤ 2 := by exact_mod_cast (show u ≤ 2 by omega)
    have hh : (s:ℝ)+u ≤ 6/5*(s+1) := by linarith
    push_cast
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg ((s:ℝ)+1)]
  · subst d
    have hn : (u:ℝ) ≤ 4 := by exact_mod_cast (show u ≤ 4 by omega)
    have hh : (s:ℝ)+u ≤ 8/5*(s+1) := by linarith
    push_cast
    linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg ((s:ℝ)+1)]
  have hn : (3:ℝ) ≤ d := by exact_mod_cast h
  have hh : (s:ℝ)+u ≤ 2*(s+1) := by linarith
  linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg ((s:ℝ)+1),
    mul_le_mul_of_nonneg_right hn (sq_nonneg ((s:ℝ)+1))]

theorem reverse_budget (hk : k+1 ≤ 2*i+1) (hd : i=j+d) (hu : u ≤ 2*d)
    (hd' : 1 ≤ d) (hs : 4 ≤ s) (hw : u ≤ s+1) :
    ((k:ℝ)+1)*u*(2*((s:ℝ)+u)^2) ≤
      12*(d:ℝ)^2*((j:ℝ)+u)*(s+1:ℝ)^2 := by
  have hh := mul_le_mul (reverse_slots hk hd hu hd') (reverse_scale hs hd' hu hw)
    (by positivity) (by positivity)
  linarith only [hh]

end Patterns.Weighted.AxisFlow
