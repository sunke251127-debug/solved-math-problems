import Patterns.AxisFlowSlots

/-!
# An affine estimate for a decreasing convex sequence

Two discrete antiderivatives separate the mass at
the last site and the second differences. The second
antiderivative is nonpositive at every nonnegative index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def firstCost (p j : ℝ) := j*(p-1-j)/2

def secondCost (p j : ℝ) := j*((j+1)*(3*p-4-2*j)/12-p^2/10)

theorem cost_nonpositive (p : ℝ) (hx : 0 ≤ x) : secondCost p x ≤ 0 := by
  unfold secondCost
  apply mul_nonpos_of_nonneg_of_nonpos hx
  linarith only [sq_nonneg (4*(x+1)-3*p),sq_nonneg p,hx]

def costTrace (p : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  firstCost p j*f j + secondCost p j*(f j-f (j+1))

theorem trace_step (p j : ℕ) (f : ℕ → ℝ) (h : f (j+1)-f (j+2) ≤ f j-f (j+1)) :
    ((p:ℝ)/2-((j:ℝ)+1))*f j-(p:ℝ)^2/10*(f j-f (j+1)) ≤
      costTrace p f (j+1)-costTrace p f j := by
  have ht := mul_nonpos_of_nonpos_of_nonneg
    (cost_nonpositive p (Nat.cast_nonneg (α:=ℝ) (j+1))) (sub_nonneg.mpr h)
  unfold costTrace firstCost secondCost
  unfold secondCost at ht
  push_cast at ht ⊢
  linarith only [ht]

theorem walk_average (p : ℕ) (f : ℕ → ℝ)
    (hf : 0 ≤ f p) (hm : f (p+1) ≤ f p)
    (hc : ∀ j, f (j+1)-f (j+2) ≤ f j-f (j+1)) :
    (∑ j ∈ range p, (((p:ℝ)/2-((j:ℝ)+1))*f j-(p:ℝ)^2/10*(f j-f (j+1)))) ≤ 0 := by
  apply le_trans (sum_le_sum (s:=range p) fun j _ => trace_step p j f (hc j))
  rw [sum_range_sub]
  have ht := mul_nonpos_of_nonpos_of_nonneg
    (cost_nonpositive p (Nat.cast_nonneg (α:=ℝ) p)) (sub_nonneg.mpr hm)
  simp only [costTrace,Nat.cast_zero,firstCost,secondCost,zero_mul,zero_div,add_zero,sub_zero]
  unfold secondCost at ht
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hf]

end Patterns.Weighted.AxisFlow
