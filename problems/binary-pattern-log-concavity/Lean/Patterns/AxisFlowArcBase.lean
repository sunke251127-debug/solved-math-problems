import Patterns.AxisFlowArcTile

/-!
# The generating series before choosing a boundary

At each score use the last tile to split the sum.
Every factor of the length generator now has a
coefficient interpretation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

def arcBase (p s r a : ℕ) (z : ℝ) (X : ℂ) :=
  arcFree s a X*arcTile p z X r

def arcBaseMark (p s r a : ℕ) (z t u : ℝ) (X : ℂ) :=
  arcFree s a X*((t:ℂ)*freeRate s a X*arcTile p z X r+arcMark p z t u X r)

def baseMark (p n s r a : ℕ) (z t u : ℝ) :=
  t*n*main p n s r a z + u*marked p n s r a z

theorem arc_main (p s r a : ℕ) (z : ℝ) :
    ArcSeries (fun n => main p n s r a z) (arcBase p s r a z) := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    refine (arc_free s a).congr (fun _ => rfl) ?_
    intro X
    rw [arcBase,arcTile,mul_one]
  | one =>
    refine (arc_sum p fun j => arc_free s (a+j+1)).congr (fun _ => rfl) ?_
    intro X
    simpa only [arcBase,arcTile,mul_one] using step_sum s a p X 1
  | more r ih ih' =>
    refine ((arc_sum p fun j => ih' (a+j+1)).add ((ih (a+p)).scale z)).congr
      (fun _ => rfl) ?_
    intro X
    unfold arcBase
    rw [step_sum,free_shift s a p]
    simp only [arcTile]
    ring

theorem base_mark_step (p n s r a : ℕ) (z t u : ℝ) :
    (∑ j ∈ range p, baseMark p n s (r+1) (a+j+1) z t u) +
        (z*baseMark p n s r (a+p) z t u+u*main p n s r (a+p) z) =
      baseMark p n s (r+2) a z t u := by
  unfold baseMark
  simp only [main,marked,sum_add_distrib,← mul_sum]
  ring

end Patterns.Weighted.AxisFlow
