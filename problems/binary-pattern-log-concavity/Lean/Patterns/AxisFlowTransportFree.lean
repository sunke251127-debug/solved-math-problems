import Patterns.AxisFlowTransportRate

/-!
# Replacing bounded coordinates by free coordinates

For arrays with positive constant term, convolution by a hit base
preserves the order. Inserting a gate therefore moves the array
no further than inserting a free coordinate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem precedes_through (hf : Precedes f g) (hg : Precedes g F)
    (hn : ∀ i, 0 ≤ f i) (hm : ∀ i, 0 < g i) (hu : ∀ i, 0 ≤ F i) :
    Precedes f F := by
  intro i j hij
  apply le_of_mul_le_mul_right _ (hm j)
  linarith only [mul_le_mul_of_nonneg_right (hf i j hij) (hu j),
    mul_le_mul_of_nonneg_left (hg i j hij) (hn j)]

theorem gate_before (p : ℕ) : Precedes (gate p) reservoir := by
  intro i j hij
  simp only [reservoir,mul_one,gate]
  split_ifs <;> first | omega | norm_num

theorem boxes_replace_one (hp : 1 ≤ p) (s q : ℕ) :
    Precedes (boxes p s (q+1)) (boxes p (s+1) q) := by
  rw [boxes_sum]
  exact (boxes_base hp s q).keep (gate_before p)

theorem boxes_replace (hp : 1 ≤ p) (s q d : ℕ) :
    Precedes (boxes p s (q+d)) (boxes p (s+d) q) := by
  induction d generalizing s with
  | zero => intro i j _; simp [mul_comm]
  | succ d ih =>
    rw [show s+d.succ=s+1+d by omega]
    exact precedes_through (boxes_replace_one hp s (q+d)) (ih (s+1))
      (boxes_nn _ _ _) (boxes_pos hp _ _) (boxes_nn _ _ _)

theorem score_rate_free (hp : 1 ≤ p) (s q d t : ℕ) :
    scoreRate p s (q+d) t ≤ scoreRate p (s+d) q t :=
  score_rate_order hp (boxes_replace hp s q d) t

end Patterns.Weighted.AxisFlow
