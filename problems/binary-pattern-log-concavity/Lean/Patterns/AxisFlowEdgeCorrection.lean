import Patterns.AxisFlowEdgeShare

/-!
# The spare unit of order covers a possible boundary

An unmarked column spends at most its two-slot
mean increment plus one. When an initial edge is
available, the order drops by at least one. This
covers the change in the means at both ends.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Eventual Switch

variable {Z : ℝ} {m : Model Z} {i j r s p n : ℕ} {u v w x y z δ : ℝ}

theorem baseline_change (m : Model Z) (hb : m.boundary = 0)
    (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2) :
    baseline m (i+2)-baseline m i ≤ premium m (i+2) := by
  have hb' : m.boundary ≤ 1 := by rw [hb]; norm_num
  have ht := lead_odd_small m hb' hx hi
  have hf := lead_factor m hb hi
  have hl : lead m (i+2) ≤ lead m (i+1) := by
    linarith only [hf,mul_nonneg (loss_nn m (i+2)) (lead_pos m (i+2)).le]
  have hw := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (baseline_band m hb' i).1)
  have hh := baseline_drop m hb hi
  apply le_of_mul_le_mul_left _ (show 0 < 1-lead m (i+2) by linarith)
  linarith only [hw,baseline_step m i,baseline_step m (i+1),
    congrArg (lead m (i+2) * ·) hh,mul_nonneg
      (show 0 ≤ 1-2*lead m (i+2) by linarith) (premium_nn m hb (i+2))]

theorem edge_cover (m : Model Z) (hb : m.boundary ≤ 1) (hp : 4 ≤ m.p)
    (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2) :
    edgeShare m (i+2)*baseline (bare m) (i+2)-edgeShare m i*baseline (bare m) i ≤
      premium (bare m) (i+2) := by
  have ht := premium_nn (bare m) rfl (i+2)
  have hl := edge_change m hb hp hi hx
  have he := edge_bounds m hb hp (i+2)
  have hh := mul_le_mul_of_nonneg_left (baseline_change (bare m) rfl hi hx) he.1
  have hw := mul_le_mul_of_nonneg_right he.2 ht
  have hu : (m.p-1)/2 ≤ baseline (bare m) i ∧ baseline (bare m) i ≤ (m.p+1)/2 :=
    baseline_band (bare m) (by change (0:ℝ) ≤ 1; norm_num) i
  rcases le_or_gt (edgeShare m (i+2)) (edgeShare m i) with h|h
  · have hs : 0 ≤ baseline (bare m) i := by linarith only [hp,hu.1]
    linarith only [hh,hw,ht,mul_le_mul_of_nonneg_right h hs]
  have hs : baseline (bare m) i ≤ m.p := by linarith only [hp,hu.2]
  linarith only [hh,hw,ht,hl,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)]

theorem two_baselines (m : Model Z) (hb : m.boundary ≤ 1) (hp : 4 ≤ m.p)
    (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2) :
    baseline (bare m) (i+1)+baseline (bare m) (i+2)-premium (bare m) (i+2) ≤
      baseline m (i+1)+baseline m (i+2) := by
  have hh := edge_cover m hb hp hi hx
  unfold baseline
  rw [bare_mean m i,bare_mean m (i+2)]
  linarith only [hh]

theorem all_budget (m : Model Z) (hp : m.p = (p:ℝ)) (hw : 4 ≤ m.p)
    (hb : m.boundary ≤ 1) (hi : (i+2)%2=1) (hx : 700 ≤ m.z/m.p^2)
    (hc : 0 ≤ Axis.firstCoeff p (i+2) m.z) (hs : s ≤ i+3)
    (hs' : m.boundary = 0 ∨ s ≤ i+2) :
    (s:ℝ)*premium (bare m) (i+2) ≤ baseline m (i+1)+baseline m (i+2)+1 := by
  have h := correction_budget (bare m) hp rfl (i:=i+1) hi hc
  have ht := premium_nn (bare m) rfl (i+2)
  push_cast at h
  rcases hs' with he|he
  · have he' : bare m = m := by cases m; simp_all [bare]
    have hh : (s:ℝ) ≤ i+3 := by exact_mod_cast hs
    rw [he'] at h ht ⊢
    linarith only [h,mul_le_mul_of_nonneg_right hh ht]
  have hh : (s:ℝ) ≤ i+2 := by exact_mod_cast he
  linarith only [h,two_baselines m hb hw hi hx,mul_le_mul_of_nonneg_right hh ht]

end Patterns.Weighted.AxisFlow
