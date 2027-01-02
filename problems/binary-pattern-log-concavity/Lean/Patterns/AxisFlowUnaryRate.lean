import Patterns.AxisFlowUnaryLeading

/-!
# Matching factors on the three neighboring rows

The excess j is now the number of singles in the
first feasible term. A single Poisson rate controls
all the matching factors under consideration.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Finset

variable {s r j i a b n k m d l : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

def unaryRate (k : ℕ) := ((k:ℝ)+10000)/2

def unaryTarget (z : ℝ) (k d j : ℕ) := z^d*poissonTerm (unaryRate k) j

theorem unary_choose (hr : r=2*d+j) :
    (d:ℝ)^j ≤ (j.factorial:ℝ)*((r-d).choose d:ℝ) ∧
    (j.factorial:ℝ)*((r-d).choose d:ℝ) ≤ ((d:ℝ)+j)^j := by
  rw [show r-d=d+j by omega,← Nat.choose_symm (show d ≤ d+j by omega),Nat.add_sub_cancel_left]
  have hu : d^j ≤ j.factorial*(d+j).choose j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left (by omega : d ≤ d+j+1-j) j).trans
      (Nat.pow_sub_le_descFactorial (d+j) j)
  have hv : j.factorial*(d+j).choose j ≤ (d+j)^j := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  exact ⟨by exact_mod_cast hu,by exact_mod_cast hv⟩

theorem unary_target (hk : 1000000000000000000 ≤ k) (hz : 0 ≤ z)
    (hl : k-2 ≤ r) (hu : r ≤ k+2) (hr : r=2*d+j) (hj : j ≤ 6006) :
    (1-1/5000)*unaryTarget z k d j ≤ unaryLead z r d ∧
      unaryLead z r d ≤ unaryTarget z k d j := by
  have h₁ : (1000000000000000000:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℝ) ≤ 2*d+6008 := by exact_mod_cast (show k ≤ 2*d+6008 by omega)
  have h₃ : 2*(d:ℝ)+2*j ≤ k+10000 := by exact_mod_cast (show 2*d+2*j ≤ k+10000 by omega)
  have h₄ : (j:ℝ) ≤ 6006 := by exact_mod_cast hj
  have hy : 0 ≤ unaryRate k := by unfold unaryRate; positivity
  have hv : (1-1/1000000000000)*unaryRate k ≤ d := by
    unfold unaryRate
    linarith only [h₁,h₂]
  have hw : (d:ℝ)+j ≤ unaryRate k := by unfold unaryRate; linarith only [h₃]
  obtain ⟨ha,hb⟩ := unary_choose hr
  obtain ⟨hm,hn⟩ := factorial_bounds (j:=j) (L:=1/5000) (R:=((r-d).choose d:ℝ)) hy
    (by norm_num : (1:ℝ)/1000000000000 ≤ 1) (by linarith only [h₄]) hv
    ⟨ha,hb.trans (pow_le_pow_left₀ (by positivity) hw _)⟩
  rw [unaryTarget,unaryLead,mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left hm (pow_nonneg hz _),
    mul_le_mul_of_nonneg_left hn (pow_nonneg hz _)⟩

end Patterns.Weighted.AxisFlow
