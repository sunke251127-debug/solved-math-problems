import Patterns.SlopeReference

/-!
# Sharpness of the global rate

For any smaller rate the proposed bound fails between zero and a
sufficiently large positive weight. This argument only uses the width
of the strip, without differentiating at the change of branch.
-/

noncomputable section
namespace Patterns.Weighted.Slope
open Axis Ray Low Set

variable {P K : ℕ} {x y d : ℝ}

theorem antitone (P K : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : reference P K y ≤ reference P K x := by
  unfold reference
  apply min_le_min le_rfl
  have ht := div_le_div_of_nonneg_right h (sq_nonneg (P:ℝ))
  rcases ht.eq_or_lt with he|he
  · rw [he]
  exact (oddGap_strict (show 1 ≤ firstOddAtLeast K by
    have := firstOddAtLeast_odd K; omega) (by positivity) he).le

theorem fall (hp : 1 ≤ P) (K : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ reference P K x - reference P K y ∧
      reference P K x - reference P K y ≤ rate P (firstOddAtLeast K)*(y-x) :=
  ⟨sub_nonneg.mpr (antitone P K hx h),by linarith only [corrected hp K hx h]⟩

theorem far (hp : 1 ≤ P) (K : ℕ) (hd : d < rate P (firstOddAtLeast K)) (a : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∀ z ≥ u, reference P K z < a-d*z := by
  let j := firstOddAtLeast K
  let v := (scale 1 j + rate P j * width P j - a)/(rate P j-d)
  refine ⟨max 0 v + 1,by positivity,?_⟩
  intro z hz
  have he : v < z := lt_of_lt_of_le (lt_add_of_le_of_pos (le_max_right _ _) one_pos) hz
  have hz' : 0 ≤ z := le_trans (by positivity) hz
  have hh := (div_lt_iff₀ (sub_pos.mpr hd)).mp he
  refine (upper hp K hz').trans_lt ?_
  change scale 1 j - rate P j * (z - width P j) < a-d*z
  change scale 1 j + rate P j * width P j - a < z*(rate P j-d) at hh
  linarith only [hh]

theorem optimal (hp : 1 ≤ P) (K : ℕ) :
    IsLeast {d : ℝ | ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      reference P K x - reference P K y ≤ d*(y-x)} (rate P (firstOddAtLeast K)) := by
  refine ⟨fun _ _ hx h => (fall hp K hx h).2,?_⟩
  intro d hd
  by_contra! h
  obtain ⟨u,hu,hh⟩ := far hp K h (reference P K 0)
  have he := hd 0 u le_rfl hu.le
  linarith only [he,hh u le_rfl]

theorem separation (hp : 1 ≤ P) (K : ℕ) (hd : 0 ≤ d)
    (hl : d ≤ rate P (firstOddAtLeast K)) {a : ℝ}
    (ha : scale 1 (firstOddAtLeast K) + d*width P (firstOddAtLeast K) < a)
    (hx : 0 ≤ x) : reference P K x < a - d*x := by
  let j := firstOddAtLeast K
  rcases le_total x (width P j) with h|h
  · have he : reference P K x ≤ scale 1 j :=
      (min_le_right (scale 1 K) (oddGap j (x/(P:ℝ)^2))).trans (by
        rw [oddGap]
        apply mul_le_of_le_one_right (by unfold scale; positivity)
        exact sub_le_self _ (mul_nonneg (by positivity) (by unfold Switch.loss; positivity)))
    linarith only [he,ha,mul_le_mul_of_nonneg_left h hd]
  have he := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)
  exact (upper hp K hx).trans_lt (by linarith only [ha,he])

end Patterns.Weighted.Slope
