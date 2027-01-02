import Patterns.AxisFlowTransportReverseProduct

/-!
# Applying the reverse comparison to the smaller hit index

Write u for the remaining sites at the smaller hit index j. The
multiplicity ratio there has numerator u and denominator u+j.
The slot estimate is applied before returning to literal counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem choose_down (hu : 1 ≤ u) (j : ℕ) :
    ((j:ℝ)+u)*((u+j-1).choose j:ℝ) = (u:ℝ)*((u+j).choose j:ℝ) := by
  have he := Nat.choose_mul_succ_eq (u+j-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u+j),show u+j-j=u by omega] at he
  rw [add_comm (j:ℝ),mul_comm,mul_comm (u:ℝ)]
  exact_mod_cast he

theorem reverse_apply (hp : 4 ≤ p) (hs : 4 ≤ s)
    (hk : k+1 ≤ 2*i+1) (hd : i=j+d) (hd' : 1 ≤ d)
    (hu : 1 ≤ u) (hu' : u ≤ 2*d) (hw : u ≤ s+1) (ht : t+p ≤ v+1)
    (ha : 12 ≤ A*((p:ℝ)*(p-1:ℝ))) :
    ((k:ℝ)+1)*(boxes p (s+1) 0 t *
      (((u+j-1).choose j:ℝ)*boxes p (s-1) (u-1) (v+2))) ≤
      A*(d:ℝ)^2*boxes p s 1 (t+p)*(((u+j).choose j:ℝ)*boxes p s u v) := by
  have hh := reverse_boxes (by omega : 1 ≤ p) (by omega : 1 ≤ s) hu ht
  have h0 := reverse_budget hk hd hu' hd' hs hw
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  have hn : 0 < (p:ℝ)-1 := by linarith
  have hy : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have h1 : (p:ℝ)*(p-1:ℝ)*(s+1:ℝ)^2*boxes p (s+1) 0 t*boxes p (s-1) (u-1) (v+2) ≤
      2*((s:ℝ)+u)^2*(boxes p s 1 (t+p)*boxes p s u v) := by linarith only [hh]
  have he := reverse_product_real (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (mul_nonneg (boxes_nn _ _ _ _) (boxes_nn _ _ _ _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (choose_down hu j) h1 h0 ha
  linarith only [he]

end Patterns.Weighted.AxisFlow
