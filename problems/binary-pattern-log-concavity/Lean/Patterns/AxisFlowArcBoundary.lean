import Patterns.AxisFlowArcRate
import Patterns.AxisFlowDilationRatio

/-!
# Length and weight marks at an arbitrary boundary

A boundary replaces the initial tile by a fixed
weight and takes one slot. It has no separate
dimer mark and does not change the initial offset.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

def arcRow (p s r a : ℕ) (z w : ℝ) (X : ℂ) :=
  arcBase p s r a z X +
    if r = 0 then 0 else (w:ℂ)*arcBase p s (r-1) a z X

def arcRowMark (p s r a : ℕ) (z w t u : ℝ) (X : ℂ) :=
  arcBaseMark p s r a z t u X +
    if r = 0 then 0 else (w:ℂ)*arcBaseMark p s (r-1) a z t u X

theorem arc_row (p s r a : ℕ) (z w : ℝ) :
    ArcSeries (fun n => mix main w p n s r a z) (arcRow p s r a z w) := by
  cases r with
  | zero =>
    refine (arc_main p s 0 a z).congr ?_ ?_
    · intro n
      rw [mix_zero]
    intro X
    simp [arcRow]
  | succ r =>
    refine ((arc_main p s (r+1) a z).add ((arc_main p s r a z).scale w)).congr ?_ ?_
    · intro n
      rw [mix_succ]
    intro X
    simp [arcRow]

theorem arc_row_mark (p s r a : ℕ) (z w t u : ℝ) :
    ArcSeries (fun n => t*n*mix main w p n s r a z + u*mix marked w p n s r a z)
      (arcRowMark p s r a z w t u) := by
  cases r with
  | zero =>
    refine (arc_base_mark p s 0 a z t u).congr ?_ ?_
    · intro n
      simp only [mix_zero,baseMark]
    intro X
    simp [arcRowMark]
  | succ r =>
    refine ((arc_base_mark p s (r+1) a z t u).add
      ((arc_base_mark p s r a z t u).scale w)).congr ?_ ?_
    · intro n
      rw [mix_succ,mix_succ,baseMark,baseMark]
      ring
    intro X
    simp [arcRowMark]

end Patterns.Weighted.AxisFlow
