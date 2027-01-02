import Patterns.AxisFlowTransportPrefix

/-!
# One bounded factor at the reverse edge

A single gate is the difference of two prefixes separated by p.
The quadratic lower bound at the earlier endpoint controls the
later shifted length with the full factor (p−1)(s+1).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem one_gate_floor (p s t : ℕ) :
    ((p:ℝ)-1)*(s+1)*((p:ℝ)*(s+1)+((t+p:ℕ):ℝ))*boxes p (s+1) 0 t ≤
      2*((t+p:ℕ):ℝ)^2*boxes p s 1 (t+p) := by
  have he := prefix_second (le_refl (t+p)) p s
  have hh := boxes_cut p s 0 (t+p)
  rw [if_pos (by omega : p ≤ t+p),Nat.add_sub_cancel] at hh
  rw [hh]
  linarith only [he,show 0 ≤ ((p:ℝ)+1)*((t+p:ℕ):ℝ)*(s+1)*boxes p (s+1) 0 t by
    have := boxes_nn p (s+1) 0 t
    positivity]

theorem shifted_ceiling (hp : 1 ≤ p) (hs : 1 ≤ s) (hu : 1 ≤ u) (v : ℕ) :
    (p:ℝ)*(s+1)*(v+1)*(v+2)*boxes p (s-1) (u-1) (v+2) ≤
      ((s:ℝ)+u)^2*((p:ℝ)*(s+1)+v)*boxes p s u v := by
  have hh := left_component hp (s-1) (u-1) v
  rw [Nat.sub_add_cancel hs,Nat.sub_add_cancel hu,
    Nat.cast_sub hs,Nat.cast_sub hu,Nat.cast_one] at hh
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have he : 0 < (s:ℝ)-1+2 := by linarith
  field_simp at hh
  have hm := boxes_nn p s u v
  linarith only [hh,
    show 0 ≤ ((s:ℝ)+u)*((p:ℝ)*(s+1)+v)*boxes p s u v by positivity]

end Patterns.Weighted.AxisFlow
