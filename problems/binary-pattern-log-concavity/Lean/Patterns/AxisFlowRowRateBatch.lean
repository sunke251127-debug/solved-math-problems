import Patterns.AxisFlowRowRates
import Mathlib.Data.List.Induction

/-!
# A list of paired spectral factors

Whenever the number of factors is even, group them
successively in blocks of four slots. The sum of the
parameters is the prescribed rate times the length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem attach_rates (hf : Kernel F ∧ Condition s F)
    (hg : Smooth G ∧ Condition t G) (hk : s+t=k) :
    Smooth (F ⊛ G) ∧ Condition k (F ⊛ G) := by
  rw [← hk]
  exact ⟨Or.inr (hg.1.right hf.1),prepend hf.1 hf.2 hg.1 hg.2⟩

theorem RateTable.batch_even (ht : RateTable b) (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ (b:ℝ))
    {w : List ℝ} (hw : InRange w) (he : w.length%2=0) :
    Smooth (Dimer.batch p z w) ∧ Condition (b*(2*w.length)) (Dimer.batch p z w) := by
  induction w using List.twoStepInduction with
  | nil =>
    rw [List.length_nil,mul_zero,mul_zero]
    exact ⟨Or.inl rfl,empty_condition⟩
  | singleton a => simp at he
  | cons_cons a c w ih _ =>
    have ha := hw a (by simp)
    have hc := hw c (by simp)
    have hn : InRange w := fun y hy => hw y (by simp [hy])
    have hf := ht.square hp (mul_nonneg ha.1 hz) (mul_le_mul ha.2 hu hz (by norm_num))
      (mul_nonneg hc.1 hz) (mul_le_mul hc.2 hu hz (by norm_num))
    simp only [List.length_cons] at he ⊢
    rw [Dimer.batch,Dimer.batch,← Length.assoc]
    exact attach_rates hf (ih hn (by omega)) (by ring)

theorem RateTable.single (ht : RateTable b) (p : ℕ) :
    Kernel (Avoid.step p) ∧ Condition b (Avoid.step p) :=
  ⟨step_kernel _,(single_condition p).increase (Or.inr (step_kernel _)) ht.lower⟩

end RowNewton

end Patterns.Weighted.AxisFlow
