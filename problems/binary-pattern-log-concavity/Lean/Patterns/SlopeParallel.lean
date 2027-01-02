import Patterns.SlopeCrossing
import Patterns.SlopeAsymptote

/-!
# All affine centers with at least the limiting rate

At exactly the limiting rate, compare intercepts. A center strictly
above the reference at zero either stays strictly above it everywhere
or crosses once. At equality of both coefficients it stays above.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Joint Ray Set Filter

variable {P K : ℕ} {c : Center} {a b : ℝ}

theorem intercept_one (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ 1) (P : ℕ) :
    intercept P (firstOddAtLeast K) = scale 1 K := by
  have := le_firstOddAtLeast K
  have h : K = 1 := by omega
  subst K
  norm_num [firstOddAtLeast,intercept,width]

theorem parallel_safe (hp : 1 ≤ P) (hk : 1 ≤ K) (ha : scale 1 K < a)
    (hl : intercept P (firstOddAtLeast K) ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    reference P K z < a - rate P (firstOddAtLeast K)*z := by
  apply lt_sub_iff_add_lt.mpr
  rcases lt_or_ge 1 (firstOddAtLeast K) with hj|hj
  · exact (parallel_strict hp hj hz).trans_le hl
  rw [← intercept_one hk hj P] at ha
  exact (parallel hp K hz).trans_lt ha

theorem parallel_crossing (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hs : ∀ z : ℝ, 0 ≤ z → 0 < c.row z c.k)
    (he : ∀ z : ℝ, 0 ≤ z → c.gap z = a - rate P (firstOddAtLeast K)*z)
    (hl : a < intercept P (firstOddAtLeast K)) :
    ∃ t, Crossing P K c t := by
  have ha := unit_strict hp hk ⟨le_rfl,zero_le_one⟩ c hc (hs _ le_rfl)
  rw [he _ le_rfl,reference_zero _ hk,mul_zero,sub_zero] at ha
  have hj : 1 < firstOddAtLeast K := by
    by_contra! h
    rw [intercept_one hk h] at hl
    exact hl.asymm ha
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((corrected_limit hp K).eventually_const_lt hl)).exists
  have hd : diff P K a (rate P (firstOddAtLeast K)) u ≤ 0 := by
    unfold diff
    exact sub_nonpos.mpr (sub_le_iff_le_add.mpr hu'.le)
  obtain ⟨t,ht,ht'⟩ := contact_of_le hk ha hu hd
  have ht₀ : contact P K c t := ⟨hc,hs t ht.le,(he t ht.le).trans ht'⟩
  have h₁ : 1 < t := lt_of_not_ge fun h =>
    (unit_strict hp hk ⟨ht.le,h⟩ c hc ht₀.2.1).ne ht₀.2.2.symm
  refine ⟨t,h₁,ht₀.algebraic hp hk ht.le,ht₀,?_,?_⟩
  · intro z hz h
    rw [he z hz]
    linarith only [ht',corrected_strict hp hj hz h]
  intro z hz
  have h := ht.le.trans hz.le
  refine ⟨hc,hs z h,?_⟩
  rw [he z h]
  linarith only [ht',corrected_strict hp hj ht.le hz]

theorem classify (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hs : ∀ z : ℝ, 0 ≤ z → 0 < c.row z c.k)
    (he : ∀ z : ℝ, 0 ≤ z → c.gap z = a-b*z)
    (hb : rate P (firstOddAtLeast K) ≤ b) :
    (rate P (firstOddAtLeast K) = b ∧ intercept P (firstOddAtLeast K) ≤ a ∧
      ∀ z : ℝ, 0 ≤ z → reference P K z < c.gap z) ∨
    ((rate P (firstOddAtLeast K) < b ∨ a < intercept P (firstOddAtLeast K)) ∧
      ∃ t, Crossing P K c t) := by
  rcases hb.eq_or_lt with e|e
  · subst b
    rcases lt_or_ge a (intercept P (firstOddAtLeast K)) with hl|hl
    · exact .inr ⟨.inr hl,parallel_crossing hp hk hc hs he hl⟩
    have ha := unit_strict hp hk ⟨le_rfl,zero_le_one⟩ c hc (hs _ le_rfl)
    rw [he _ le_rfl,reference_zero _ hk,mul_zero,sub_zero] at ha
    refine .inl ⟨rfl,hl,fun z hz => ?_⟩
    rw [he z hz]
    exact parallel_safe hp hk ha hl hz
  exact .inr ⟨.inl e,Descends.crossing ⟨hc,hs,a,b,e,he⟩ hp hk⟩

end Patterns.Weighted.Slope
