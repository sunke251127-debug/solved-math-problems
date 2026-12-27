import Patterns.HermiteRateBound

/-!
# Sharp constants and a uniform gap to every other index

The ordinary profile has two maximizing indices. After a
boundary correction the sharp bound is smaller and there is
just one maximizing index. Both gaps to the rest are explicit.
-/

noncomputable section
namespace Patterns.Weighted.HermiteRate
open Hermite

variable {e : Bool} {r : ℕ}

theorem at_top (ht : top e r) : bound e r = peak e := by
  cases e
  · rcases (show r=0 ∨ r=1 from ht) with rfl|rfl <;> norm_num [bound,peak]
  obtain rfl : r=3 := ht
  norm_num [bound,peak]

theorem plain_rest (hr : 2 ≤ r) : bound false r ≤ runnerUp false := by
  obtain ⟨s,rfl⟩ : ∃ s, r=s+2 := ⟨r-2,by omega⟩
  change 4*(((s+2:ℕ):ℝ)+1)/((((s+2:ℕ):ℝ)+2)*(((s+2:ℕ):ℝ)+3)) ≤ 3/5
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [show 0 ≤ 3*(s:ℝ)^2+7*s by positivity]

theorem boundary_rest (hr : r ≠ 3) : bound true r ≤ runnerUp true := by
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ 4 ≤ r by omega) with rfl|rfl|rfl|hu
  · norm_num [bound,runnerUp]
  · norm_num [bound,runnerUp]
  · norm_num [bound,runnerUp]
  obtain ⟨s,rfl⟩ : ∃ s, r=s+4 := ⟨r-4,by omega⟩
  change 4*(((s+4:ℕ):ℝ)+1)*(((s+4:ℕ):ℝ)+2) /
      ((((s+4:ℕ):ℝ)+3)*(((s+4:ℕ):ℝ)+4)^2) ≤ 15/56
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [show 0 ≤ 15*(s:ℝ)^3+121*(s:ℝ)^2+176*s by positivity]

theorem other (ht : ¬top e r) : bound e r ≤ runnerUp e := by
  cases e
  · change ¬(r=0 ∨ r=1) at ht
    exact plain_rest (by omega)
  exact boundary_rest ht

theorem best (e : Bool) (r : ℕ) : bound e r ≤ peak e := by
  by_cases ht : top e r
  · exact (at_top ht).le
  exact (other ht).trans (gap e).2.le

theorem best_iff : bound e r = peak e ↔ top e r := by
  refine ⟨fun h => ?_,at_top⟩
  by_contra ht
  exact ((other ht).trans_lt (gap e).2).ne h

theorem second : bound false 2 = runnerUp false ∧ bound true 4 = runnerUp true := by
  norm_num [bound,runnerUp]

end Patterns.Weighted.HermiteRate
