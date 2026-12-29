import Patterns.AxisFlowTransportPilePair

/-!
# Reflection of the cubic correction

The correction is symmetric about d. Fold the two terms corresponding to
the same distance from d before summing the convexity bound.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_reflect_lower (hi : i ≤ d) : hitWedge d (2*d-i)=hitWedge d i := by
  rw [wedge_right (by omega : d ≤ 2*d-i),hitWedge,if_pos hi,show 2*d+3-(2*d-i)=i+3 by omega]

theorem HitBase.pile_pair_lower (hf : HitBase f) (hi : i ≤ d) (s t : ℕ) :
    let Y := hitPile f (s+2)
    hitWedge d i*Y t+hitWedge d (2*d-i)*Y t ≤
      hitWedge d i*hitLag i Y (d+t)+hitWedge d (2*d-i)*hitLag (2*d-i) Y (d+t) := by
  intro Y
  have hl : hitLag i Y (d+t) = Y (t+(d-i)) := by
    rw [hitLag,if_pos (by omega : i ≤ d+t),show d+t-i=t+(d-i) by omega]
  have hr : hitLag (2*d-i) Y (d+t) = hitLag (d-i) Y t := by
    simp only [hitLag,show 2*d-i ≤ d+t ↔ d-i ≤ t by omega,show d+t-(2*d-i)=t-(d-i) by omega]
  rw [hl,hr,wedge_reflect_lower hi,← mul_add,← mul_add,← two_mul]
  exact mul_le_mul_of_nonneg_left (hf.pile_pair s t (d-i)) (wedge_nn _ _)

theorem HitBase.pile_pair_sum (hf : HitBase f) (d s t : ℕ) :
    (∑ i ∈ range (2*d+1), hitWedge d i)*hitPile f (s+2) t ≤
      ∑ i ∈ range (2*d+1), hitWedge d i*hitLag i (hitPile f (s+2)) (d+t) := by
  rw [sum_mul]
  apply reflection_le
  intro i hi
  rw [Nat.add_sub_cancel]
  have hi' := mem_range.mp hi
  rcases le_total i d with hl|hl
  · exact hf.pile_pair_lower hl s t
  have hh := hf.pile_pair_lower (show 2*d-i ≤ d by omega) s t
  dsimp only at hh
  rw [show 2*d-(2*d-i)=i by omega] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
