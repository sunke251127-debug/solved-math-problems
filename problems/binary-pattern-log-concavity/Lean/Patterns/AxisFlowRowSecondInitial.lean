import Patterns.AxisFlowRowWideLinear
import Patterns.AxisFlowRowRateActual
import Patterns.AxisFlowRowFourSecond

/-!
# Strict comparison through weight four at the second cutoff

Use the rate two path estimate through weight two and the
rate four estimate from two to four. The small-score
and small-width cases are independent of these estimates.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint

variable {c : Center} {z : ℝ}

theorem second_wide_initial (hp : 5 ≤ c.p) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hu : z ≤ 4)
    (hi : 0 < c.row z c.k) : (2-z)/3 < c.gap z := by
  have hn := zero_le_one.trans hz
  have h : RowNewton.AtRate 2 c.p z ∨ 2 ≤ z ∧ RowNewton.AtRate 4 c.p z := by
    rcases le_total z 2 with hs|hs
    · exact .inl (RowNewton.rate_two hp hn hs)
    exact .inr ⟨hs,RowNewton.rate_four hp hn hu⟩
  apply WideRow.lift_strict (y:=(2-z)/3) (by omega) hk hn hi
    (by linarith [Nat.cast_nonneg (α:=ℝ) c.k])
  intro Z m e n r s hm hb hr hrk hl hs hl' hc
  subst z
  exact WideRow.rate_gain h hp hz hb hk hr hrk hl hs hl' hc

theorem second_initial_strict (hz : z ∈ Set.Icc (0:ℝ) 4) (hc : c.fits 2 1)
    (hi : 0 < c.row z c.k) : reference 2 1 z < c.gap z := by
  rcases le_or_gt z 1 with h|h
  · exact unit_strict (by decide) le_rfl ⟨hz.1,h⟩ c hc hi
  rcases le_or_gt c.k 3 with hk|hk
  · exact low_one (by decide) hc hk hz.1 hi
  have hp := hc.1
  rcases (show c.p=2 ∨ c.p=3 ∨ c.p=4 ∨ 5 ≤ c.p by omega) with hw|hw|hw|hw
  · exact second_two hw hz.1 hi
  · exact second_three hw hz.1 hi
  · exact second_four hw hz.1 hi
  rw [reference_one (P:=2) (by decide) hz.1]
  norm_num [scale,Ray.rate]
  linarith only [second_wide_initial hw hk h.le hz.2 hi]

theorem second_initial_unattained (hz : z ∈ Set.Icc (0:ℝ) 4) :
    reference 2 1 z ∉ values 2 1 z := by
  rintro ⟨c,hc,hi,he⟩
  exact (second_initial_strict hz hc hi).ne he

theorem second_initial : Set.Icc 0 4 ⊆ valid 2 1 := by
  intro z hz
  exact (valid_iff (by decide) le_rfl hz.1).mpr fun _ hc hi =>
    (second_initial_strict hz hc hi).le

theorem second_initial_glb (hz : z ∈ Set.Icc (0:ℝ) 4) :
    IsGLB (values 2 1 z) (reference 2 1 z) :=
  (second_initial hz).2

theorem second_initial_formula (hz : z ∈ Set.Icc (0:ℝ) 4) :
    IsGLB (values 2 1 z) ((2-z)/3) ∧ (2-z)/3 ∉ values 2 1 z := by
  have he : reference 2 1 z = (2-z)/3 := by
    rw [reference_one (P:=2) (by decide) hz.1]
    norm_num [scale,Ray.rate]
    <;> ring
  rw [← he]
  exact ⟨second_initial_glb hz,second_initial_unattained hz⟩

end Patterns.Weighted.AxisFlow
