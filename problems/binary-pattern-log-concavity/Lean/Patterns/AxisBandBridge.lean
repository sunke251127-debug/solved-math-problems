import Patterns.AxisBandHole
import Patterns.AxisBandSlopes

/-!
# Testing both sides at a single unrestricted success

The left comparison is made at the first recovery. The right
comparison is made at the departure in the column of the second
recovery. The two comparisons share the original reference at b.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis Low

variable {P K J : ℕ} {u b v : ℝ} {c : Center}

theorem Point.lower (h : Point P K .right v c) (hv : 0 < v)
    {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g v) (he : reference P K v = g v)
    (hs : ∀ z, reference P K z ≤ g z) : fall g v ≤ fall c.gap v := by
  have hc := h.2.2
  apply right_order hv (center_smooth hc.1.2.1) hg (hc.1.2.2.trans he)
  exact hc.2.mono fun z hz => hz.2.2.le.trans (hs z)

theorem Point.right_odd (h : Point P K .right v c) (hp : 1 ≤ P) (hv : 0 < v)
    (he : oddBranch P (firstOddAtLeast K) v ≤ scale 1 K) :
    drop P (firstOddAtLeast K) v ≤ fall c.gap v := by
  have hh := h.lower hv (branch_deriv hp hv (firstOddAtLeast_odd K)).differentiableAt
    (min_eq_right he) (fun _ => min_le_right _ _)
  rwa [odd_fall hp hv (firstOddAtLeast_odd K)] at hh

theorem Point.right_nonneg (h : Point P K .right v c) (hp : 1 ≤ P) (hv : 0 < v) :
    0 ≤ fall c.gap v := by
  rcases le_total (oddBranch P (firstOddAtLeast K) v) (scale 1 K) with he|he
  · exact (drop_pos hp hv _).le.trans (h.right_odd hp hv he)
  have hh := h.lower hv (hasDerivAt_const v (scale 1 K)).differentiableAt
    (min_eq_left he) (fun _ => min_le_left _ _)
  rwa [flat_fall] at hh

theorem odd_anti (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : 0 < u) (h : u ≤ v) :
    oddBranch P (firstOddAtLeast K) v ≤ oddBranch P (firstOddAtLeast K) u := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (oddGap_strict (firstOddAtLeast_pos K hk) (by positivity)
    (div_lt_div_of_pos_right h (show 0 < (P:ℝ)^2 by positivity))).le

theorem drop_mono (hp : 1 ≤ P) (hu : 0 < u) (h : u ≤ v) (j : ℕ) :
    drop P j u ≤ drop P j v := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (drop_strict hp hu h j).le

theorem Edge.before (h : Edge P K J .left u c) (hp : 1 ≤ P) (hk : 1 ≤ K) (hu : u ≤ b) :
    fall c.gap u ≤ drop P (firstOddAtLeast K) b ∧
      (scale 1 K ≤ oddBranch P (firstOddAtLeast K) b → fall c.gap u ≤ 0) := by
  have ha := zero_lt_one.trans (h.arithmetic hp hk).2
  exact ⟨(h.left_bound hp ha).trans (drop_mono hp ha hu _),
    fun he => h.left_flat ha (he.trans (odd_anti hp hk ha hu))⟩

theorem Point.after (h : Point P K .right v c) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hb : 0 < b) (hv : b ≤ v) :
    0 ≤ fall c.gap v ∧ (oddBranch P (firstOddAtLeast K) b ≤ scale 1 K →
      drop P (firstOddAtLeast K) b ≤ fall c.gap v) :=
  ⟨h.right_nonneg hp (hb.trans_le hv),fun he =>
    (drop_mono hp hb hv _).trans
      (h.right_odd hp (hb.trans_le hv) ((odd_anti hp hk hb hv).trans he))⟩

end Patterns.Weighted.AxisBand
