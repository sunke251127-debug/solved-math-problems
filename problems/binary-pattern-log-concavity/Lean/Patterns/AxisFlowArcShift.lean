import Patterns.AxisFlowArcWords
import Patterns.AxisFlowDilationContact

/-!
# Moving the extraction by one integer

Multiplication by X/x and x/X on the circle gives
the preceding and following length at a common
normalization. A positive score removes the constant
term needed for division by X.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X : ℂ}

inductive ArcSide
  | before | after

def ArcSide.index : ArcSide → ℕ → ℕ
  | .before, n => n-1
  | .after, n => n+1

def ArcSide.factor : ArcSide → ℝ → ℝ
  | .before, x => x⁻¹
  | .after, x => x

def ArcSide.phase : ArcSide → ℝ → ℂ → ℂ
  | .before, x, X => X/x
  | .after, x, X => x/X

def arcMove (d : ArcSide) (x : ℝ) (c : Center) (i : ℕ) (z : ℝ) (X : ℂ) :=
  d.phase x X * arcWords c i z X

def arcMoved (d : ArcSide) (x : ℝ) (c : Center) (i : ℕ) (z : ℝ) (n : ℕ) :=
  if n=0 ∧ d.index n=0 then 0 else d.factor x * atLength main c (d.index n) i z

theorem arc_move (d : ArcSide) (x : ℝ) (c : Center) (hi : 1 ≤ i) (z : ℝ) :
    ArcSeries (arcMoved d x c i z) (arcMove d x c i z) := by
  cases d with
  | before =>
    refine ((arc_words c i z).prev.scale x⁻¹).congr ?_ ?_
    · intro n
      by_cases h : n=0 <;> simp [arcMoved,ArcSide.index,ArcSide.factor,h]
    intro X
    simp only [arcMove,ArcSide.phase,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  | after =>
    refine (((arc_words c i z).next (empty_length c hi z)).scale x).congr ?_ ?_
    · intro n
      simp [arcMoved,ArcSide.index,ArcSide.factor]
    intro X
    simp only [arcMove,ArcSide.phase]
    ring

theorem ArcSide.close (d : ArcSide) (n : ℕ) : n ≤ d.index n+1 := by
  cases d <;> simp only [ArcSide.index] <;> omega

theorem ArcSide.valid (d : ArcSide) (hn : 2 ≤ n) : 1 ≤ d.index n := by
  have := d.close n
  omega

theorem arc_moved (d : ArcSide) (x : ℝ) (hn : 2 ≤ c.n) (i : ℕ) (hz : 0 ≤ z) :
    arcMoved d x c i z c.n = d.factor x * counts c z (d.index c.n) i := by
  rw [arcMoved,if_neg (by omega),at_count c (d.valid hn) i hz]

end Patterns.Weighted.AxisFlow
