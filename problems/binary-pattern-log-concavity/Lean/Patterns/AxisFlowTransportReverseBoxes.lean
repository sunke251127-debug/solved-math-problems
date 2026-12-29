import Patterns.AxisFlowTransportOffset

/-!
# The two length factors on the reverse support edge

The estimates for the two columns share the factor p(s+1)+T.
After cancellation the comparison depends only on the width and
the numbers of free and bounded components.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem reverse_boxes (hp : 1 ≤ p) (hs : 1 ≤ s) (hu : 1 ≤ u) (ht : t+p ≤ v+1) :
    (p:ℝ)*(p-1:ℝ)*(s+1:ℝ)^2*boxes p (s+1) 0 t*boxes p (s-1) (u-1) (v+2) ≤
      2*((s:ℝ)+u)^2*boxes p s 1 (t+p)*boxes p s u v := by
  have hx := boxes_nn p (s+1) 0 t
  have hy := boxes_nn p s u v
  have hp' : 0 < ((t+p:ℕ):ℝ) := by exact_mod_cast (show 0 < t+p by omega)
  have hh : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp)
  have hl := mul_le_mul_of_nonneg_right (one_gate_floor p s t)
    (show 0 ≤ ((s:ℝ)+u)^2*boxes p s u v by positivity)
  have hr := mul_le_mul_of_nonneg_right (ceiling_at hp hs hu ht)
    (show 0 ≤ ((p:ℝ)-1)*(s+1)*boxes p (s+1) 0 t by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp')
  linarith only [hl,hr]

theorem reverse_slots (hk : k+1 ≤ 2*i+1) (hd : i=j+d)
    (hu : u ≤ 2*d) (hd' : 1 ≤ d) :
    ((k:ℝ)+1)*u ≤ 4*(d:ℝ)*((j:ℝ)+u) := by
  have h1 : (k:ℝ)+1 ≤ 2*i+1 := by exact_mod_cast hk
  have h2 : (u:ℝ) ≤ 2*d := by exact_mod_cast hu
  have h3 : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have h4 : (i:ℝ) = j+d := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) u),
    congrArg (fun x : ℝ => x*u) h4,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d)
      (Nat.cast_nonneg (α:=ℝ) u)]

end Patterns.Weighted.AxisFlow
