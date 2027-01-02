import Patterns.UniformWords
import Patterns.JointBound
import Patterns.LongPatternReference

/-!
# An all-activity bound on the fall of a finite gap

The zero-activity gap retains the limit at this actual score and
an explicit margin at every finite word length. Positivity of the
middle coefficient is transferred using the exact support theorem.
-/

noncomputable section
namespace Patterns.Weighted.Uniform
open Axis

variable {p B b x y H z : ℝ} {c : Center}

theorem quotient (hp : 0 < p) (hb : 0 < b) (hB : b ≤ B) (hy : 0 ≤ y)
    (h : p^2*(x-y) ≤ H*B^2) : x/B^2 ≤ y/b^2 + H/p^2 := by
  have ht := hb.trans_le hB
  have he : (x-y)/B^2 ≤ H/p^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  have hs := div_le_div_of_nonneg_left hy (sq_pos_of_pos hb)
    (pow_le_pow_left₀ hb.le hB 2)
  rw [sub_div] at he
  linarith only [he,hs]

theorem positive_zero (hz : 0 ≤ z) (hp : 2 ≤ c.p) (hb : 0 < c.row z c.k) :
    0 < c.row 0 c.k := (c.support_fixed le_rfl hp c.k).mpr ((c.support_fixed hz hp c.k).mp hb)

theorem fall (hz : 0 ≤ z) (hp : 16*(c.k+3) ≤ c.p) (hb : 0 < c.row z c.k) :
    c.gap 0 - 8704*((c.k:ℝ)+3)^5*z/(c.p:ℝ)^2 ≤ c.gap z := by
  have ht : 0 < (c.p:ℝ) := by exact_mod_cast c.hp
  have h₀ := positive_zero hz (by omega) hb
  have hh := quotient ht h₀ (increase hz c c.k)
    (mul_nonneg (c.row_nonneg (c.k-1) le_rfl) (c.row_nonneg (c.k+1) le_rfl))
    (product hz hp)
  have hl : 0 ≤ 8704*((c.k:ℝ)+3)^4*z/(c.p:ℝ)^2 := by positivity
  unfold Center.gap
  simp only [div_eq_mul_inv] at hh hl ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (c.k:ℝ)+1)]

theorem lower (hz : 0 ≤ z) (hp : 16*(c.k+3) ≤ c.p) (hb : 0 < c.row z c.k) :
    scale 1 c.k + 1/(3*(c.n:ℝ)) - 8704*((c.k:ℝ)+3)^5*z/(c.p:ℝ)^2 ≤ c.gap z := by
  have hh := LongPattern.third (P:=1) le_rfl c.hk (z:=0) le_rfl
    (c:=c) ⟨c.hp,le_rfl⟩ (by omega) (by simp)
    (positive_zero hz (by omega) hb)
  rw [Joint.reference_zero _ c.hk] at hh
  linarith only [hh,fall hz hp hb]

end Patterns.Weighted.Uniform
