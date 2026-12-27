import Patterns.AxisFlowOddCeiling

/-!
# A bound on the monomer count from the first correction

A large loss at the first odd score and a nonnegative
first correction put a linear ceiling on the expected
number of single steps.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem large_mean (m : Model Z) (hp : m.p = (p:ℝ)) (hw : 55 ≤ m.p)
    (hb : m.boundary = 0) (hj : 278 ≤ j) (ho : j%2=1) (hc : 0 ≤ firstCoeff p j m.z)
    (hl : 79/100 ≤ ((j:ℝ)+1)*scaleLoss m j) : monomers m j ≤ 7/5*m.p := by
  have ht := premium_cap m hp hb ho hc
  have he := loss_nn m j
  have hj' : (278:ℝ) ≤ j := by exact_mod_cast hj
  have hm : 1+scaleLoss m j ≤ 4/3*((j:ℝ)+1)*scaleLoss m j := by
    linarith only [hl,mul_le_mul_of_nonneg_right hj' he]
  have hv := mul_le_mul_of_nonneg_left hm (show 0 ≤ m.p+2 by linarith)
  rw [premium,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  have hu : 0 < ((j:ℝ)+1)*scaleLoss m j := by linarith
  apply le_of_mul_le_mul_right _ hu
  have hb' : 4/3*(m.p+2) ≤ 7/5*m.p := by linarith only [hw]
  linarith only [ht,hv,mul_le_mul_of_nonneg_right hb' hu.le]

theorem mean_at_slot (m : Model Z) (hp : m.p = (p:ℝ)) (hw : 55 ≤ m.p)
    (hb : m.boundary = 0) (hj : j%2=1) (hr : r%2=1) (hi : j ≤ r)
    (hs : 200*(r+1) ≤ 201*(j+1)) (hl : monomers m j ≤ 3/2*m.p) :
    monomers m r ≤ 8/5*m.p := by
  have he := mean_move m hp hb hj hr hi
  have hs' : 200*((r:ℝ)+1) ≤ 201*((j:ℝ)+1) := by exact_mod_cast hs
  have hp' : 1 ≤ p := by
    rw [hp] at hw
    exact_mod_cast (show (1:ℝ) ≤ p by linarith)
  have hc := coord_mem hp' m.hz
  have ht := mul_le_mul_of_nonneg_left (add_le_add hl hc.2) (show 0 ≤ (r:ℝ)+1 by positivity)
  have hu := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 3/2*m.p+1 by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
  linarith only [he,ht,hu,mul_le_mul_of_nonneg_left hw (show 0 ≤ (j:ℝ)+1 by positivity),
    mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) hc.1,Nat.cast_nonneg (α:=ℝ) j]

end Patterns.Weighted.AxisFlow
