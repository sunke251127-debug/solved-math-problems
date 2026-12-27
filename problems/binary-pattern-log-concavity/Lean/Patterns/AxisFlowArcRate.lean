import Patterns.AxisFlowArcBase

/-!
# Marking length and activity in one recurrence

The constants are arbitrary. A length mark and a
dimer mark each add a product-rule term, including
the dimer's full displacement.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

theorem base_rate_step (p s r a : ℕ) (z t u : ℝ) (X : ℂ) :
    (∑ j ∈ range p, arcBaseMark p s (r+1) (a+j+1) z t u X) +
        ((z:ℂ)*arcBaseMark p s r (a+p) z t u X+(u:ℂ)*arcBase p s r (a+p) z X) =
      arcBaseMark p s (r+2) a z t u X := by
  unfold arcBaseMark arcBase
  rw [step_mark,free_shift s a p,rate_shift s a p]
  simp only [arcTile,arcMark]
  ring

theorem arc_base_mark (p s r a : ℕ) (z t u : ℝ) :
    ArcSeries (fun n => baseMark p n s r a z t u) (arcBaseMark p s r a z t u) := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero =>
    refine ((arc_free_length s a).scale t).congr ?_ ?_
    · intro n
      simp [baseMark,main,marked,mul_assoc]
    intro X
    simp [arcBaseMark,arcTile,arcMark]
    <;> ring
  | one =>
    refine (arc_sum p fun j => (arc_free_length s (a+j+1)).scale t).congr ?_ ?_
    · intro n
      simp only [baseMark,main,marked,mul_zero,add_zero,← mul_sum,mul_assoc]
    intro X
    have hh := step_mark s a p t X 1 0
    simp only [mul_one,add_zero,mul_zero] at hh
    simp only [arcBaseMark,arcTile,arcMark,mul_assoc]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  | more r ih ih' =>
    exact ((arc_sum p fun j => ih' (a+j+1)).add
      (((ih (a+p)).scale z).add ((arc_main p s r (a+p) z).scale u))).congr
        (fun n => base_mark_step p n s r a z t u) (base_rate_step p s r a z t u)

end Patterns.Weighted.AxisFlow
