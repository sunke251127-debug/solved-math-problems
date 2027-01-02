import Patterns.FiniteAxisOrder

/-!
# Converting a same-order error into a score bound

The center order can exceed the score by one. In that
case the boundary vanishes. When they agree, the score
normalization leaves a small allowance even at zero loss.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Low Switch

variable {P K k r s i j p n : ℕ} {c : Center} {x z e : ℝ}

def target (k s : ℕ) (e : ℝ) := ((k:ℝ)+1)/((s:ℝ)+1)*(1-(s:ℝ)*e)

theorem target_flat (hs : s ≤ k+1) : scale 1 k ≤ target k s 0 := by
  have hh : (s:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hs
  simp only [target,mul_zero,sub_zero,mul_one,scale]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem target_same (k : ℕ) (e : ℝ) : target k k e = 1-(k:ℝ)*e := by
  rw [target,div_self (by positivity),one_mul]

theorem target_boundary (hk : 1 ≤ k) (hr : k ≤ r) :
    scale 1 k ≤ target k k (1/((r:ℝ)*(r+2))) := by
  rw [target_same,scale]
  have he : (k:ℝ) ≤ r := by exact_mod_cast hr
  have hr' : 0 < r := by omega
  have hk' : 0 < k := hk
  have hh : (k:ℝ)*(1/((r:ℝ)*(r+2))) ≤ 1/((k:ℝ)+2) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul he (by linarith) (by positivity) (by positivity)
  have hu : ((k:ℝ)+1)/(k+1+1) = 1-1/((k:ℝ)+2) := by
    rw [show (k:ℝ)+1+1=k+2 by ring]
    field_simp
    <;> ring
  linarith only [hu,hh]

theorem target_odd (hx : 0 ≤ x) (hr : k ≤ r)
    (hs : k ≤ s) (ht : r+s ≤ 2*k+1) :
    oddGap r x ≤ target k s (loss r x) := by
  have he : 0 ≤ loss r x := by unfold loss; positivity
  by_cases hh : s=k
  · rw [hh,target_same,oddGap,scale,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have hr' : (k:ℝ) ≤ r := by exact_mod_cast hr
    have hw := mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (r:ℝ)+1+1)
    linarith only [mul_le_mul_of_nonneg_right hw he,he]
  have hr' : r=k := by omega
  rw [show s=k+1 by omega,hr',oddGap,scale,target,Nat.cast_succ]

end Patterns.Weighted.AxisFlow
