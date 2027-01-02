import Patterns.RayCritical

/-!
# Identifying both difference quotients at the corner

Iterate the exact rational difference quotient in reciprocal length.
Uniqueness of the limits identifies the first two values with the
coefficients computed directly from the top activity terms.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint Filter Topology Second

variable {t : ℝ}

theorem step_limit (f : Fraction) (h : atPair t 0 f.bot ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ)*(f.val t (1/n) - f.val t 0))
      atTop (𝓝 (f.step.val t 0)) := by
  apply ((f.step.joint (f.step_nonzero h)).comp (constant_weight t)).congr'
  filter_upwards [(constant_weight t).eventually (f.rescale h)] with n hn
  exact hn.symm

theorem coefficients (f : Fraction) (h : atPair 0 0 f.bot ≠ 0)
    {v a b : ℝ} (he : Expands (fun n : ℕ => f.val 0 (1/n)) v a b) :
    f.step.val 0 0 = -a ∧ f.step.step.val 0 0 = b := by
  have h₀ : f.val 0 0 = v := tendsto_nhds_unique
    ((f.joint h).comp (constant_weight 0)) he.leading
  have ht := step_limit f h
  rw [h₀] at ht
  have h₁ := tendsto_nhds_unique ht he.first
  refine ⟨h₁,tendsto_nhds_unique (step_limit f.step (f.step_nonzero h)) ?_⟩
  apply he.second.congr'
  filter_upwards [(constant_weight 0).eventually (f.rescale h)] with n hn
  change (n:ℝ)*(f.val 0 (1/n)-f.val 0 0) = f.step.val 0 (1/n) at hn
  rw [← hn,h₀,h₁,sub_neg_eq_add]

variable (c : Center)

theorem first_origin (hb : c.base = true) (hs : c.start = true) (ho : c.k%2 = 1) :
    (compactGap c).step.val 0 0 = rate c.p c.k*((c.p:ℝ)-c.k) := by
  rw [(coefficients _ (regular_zero c) (iv_exp c hb hs ho)).1]
  ring

theorem second_origin (hb : c.base = true) (hs : c.start = true) (ho : c.k%2 = 1)
    (hk : c.k = c.p) :
    (compactGap c).step.step.val 0 0 = rate c.p c.k * curvature c.k := by
  rw [(coefficients _ (regular_zero c) (iv_exp c hb hs ho)).2,← hk,quad_diagonal]
  ring

theorem second_positive (hb : c.base = true) (hs : c.start = true) (ho : c.k%2 = 1)
    (hk : c.k = c.p) : 0 < (compactGap c).step.step.val 0 0 := by
  rw [second_origin c hb hs ho hk]
  exact mul_pos (rate_pos c.hp _) (by unfold curvature; positivity)

end Patterns.Weighted.Ray
