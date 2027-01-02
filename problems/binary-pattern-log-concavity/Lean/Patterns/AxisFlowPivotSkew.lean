import Patterns.AxisFlowPivotShortEdge

/-!
# Summation by parts on pairs of hit indices

A weighted two-by-two minor can be summed after moving the prior
operator back onto its weight. The zero at the upper endpoint is the
only support hypothesis. The weight may depend on both hit indices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitDrift (W : ℕ → ℕ → ℝ) (f g : Coeffs) (i j : ℕ) :=
  W i (j+1)*f i*g j + W j (i+1)*f j*g i

theorem hit_drift_sum (W : ℕ → ℕ → ℝ) (ht : g N=0) :
    hitGrid N (hitDrift W f g) =
      2*hitGrid N (fun i j => W i j*f i*prior g j) := by
  have he (i : ℕ) :
      ∑ j ∈ range (N+1), W i j*f i*prior g j =
        ∑ j ∈ range (N+1), W i (j+1)*f i*g j := by
    rw [sum_range_succ',sum_range_succ (fun j => W i (j+1)*f i*g j)]
    simp only [prior,ht,mul_zero,add_zero]
  unfold hitGrid hitDrift
  simp only [sum_add_distrib,he]
  rw [sum_comm (f:=fun i j => W j (i+1)*f j*g i),two_mul]

theorem hit_drift_nonpos (W : ℕ → ℕ → ℝ) (ha : ∀ i j, W i j = -W j i)
    (hs : ∀ i j, j ≤ i → 0 ≤ W i j) (hc : Precedes f (prior g)) (ht : g N=0) :
    hitGrid N (hitDrift W f g) ≤ 0 := by
  have h (i j : ℕ) : W i j*f i*prior g j+W j i*f j*prior g i ≤ 0 := by
    rcases le_total j i with he|he
    · rw [ha j i]
      linarith only [mul_le_mul_of_nonneg_left (hc j i he) (hs i j he)]
    rw [ha i j]
    linarith only [mul_le_mul_of_nonneg_left (hc i j he) (hs j i he)]
  rw [hit_drift_sum W ht,two_mul]
  unfold hitGrid
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_nonpos fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_nonpos fun j _ => h j i

end Patterns.Weighted.AxisFlow
