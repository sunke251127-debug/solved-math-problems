import Patterns.AxisFlowRowGridBlocks
import Patterns.AxisFlowRowFourTile
import Patterns.AxisFlowRowParameters
import Mathlib.Data.List.Induction

/-!
# Pairing consecutive spectral factors

Two consecutive factors occupy four slots and use
parameter seven. The empty convolution is handled
separately, so no positivity at length zero is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def Budget (t : ℕ) (F : Coeffs) : Prop := Smooth F ∧ Condition t F

theorem Block.attach (hf : Block s F) (hg : Budget t G) (hb : s+t ≤ k) :
    Budget k (F ⊛ G) := by
  have hh : Smooth (F ⊛ G) := Or.inr (hg.1.right hf.1)
  exact ⟨hh,(prepend hf.1 hf.2 hg.1 hg.2).increase hh hb⟩

theorem scaled_weight (hz : 0 ≤ z) (hu : z ≤ 16/5) (hx : 0 ≤ x ∧ x ≤ 4) :
    0 ≤ x*z ∧ x*z ≤ 13 :=
  ⟨mul_nonneg hx.1 hz,le_trans (mul_le_mul hx.2 hu hz (by norm_num)) (by norm_num)⟩

theorem even_batch (hz : 0 ≤ z) (hu : z ≤ 16/5) {w : List ℝ}
    (hw : InRange w) (he : w.length%2=0) :
    Budget (4*w.length-1) (Dimer.batch 4 z w) := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨Or.inl rfl,empty_condition⟩
  | singleton a => simp at he
  | cons_cons a b w ih _ =>
    have ha := scaled_weight hz hu (hw a (by simp))
    have hb := scaled_weight hz hu (hw b (by simp))
    have ht : InRange w := fun c hc => hw c (by simp [hc])
    simp only [List.length_cons] at he ⊢
    rw [Dimer.batch,Dimer.batch,← Length.assoc]
    exact (square_block ha.1 ha.2 hb.1 hb.2).attach (ih ht (by omega)) (by omega)

end RowNewton

end Patterns.Weighted.AxisFlow
