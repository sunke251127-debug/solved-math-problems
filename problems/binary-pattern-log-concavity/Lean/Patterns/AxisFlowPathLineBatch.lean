import Patterns.AxisFlowPathLineIntervals

/-!
# Applying the grouped factorization

A paired block costs four slots in the lower range and eight in the higher range. The extra cost is paid only once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem Table.batch (h : Table p z e b) {w : List ℝ} (hw : PathPairs.Paired w) :
    Budget (cost e (2*w.length)) (Dimer.batch p z w) := by
  induction hw with
  | nil =>
    have ha : cost e (2*(([] : List ℝ).length))=0 := by cases e <;> rfl
    rw [ha]
    exact ⟨Or.inl rfl,empty_condition⟩
  | @cons x y w hx hy hu _ ih =>
    rw [Dimer.batch,Dimer.batch,← Length.assoc,List.length_cons,List.length_cons]
    exact (h.four x y hx hy hu).attach ih (by cases e <;> simp only [cost,if_true,
      Bool.false_eq_true,if_false] <;> omega)

theorem Table.even (h : Table p z e b) (n : ℕ) :
    Budget (cost e (2*n)+b) (unmarked p z (2*n)) := by
  rcases PathPairs.even n with ⟨w,hw,hl,hr⟩|⟨x,w,hx,hu,hw,hl,hr⟩
  · rw [unmarked,hr,← hl,batch_eq]
    have hh := h.batch hw
    exact ⟨hh.1,hh.2.increase hh.1 (by omega)⟩
  rw [unmarked,hr,show n=(x::w).length by simp [hl],batch_eq,Dimer.batch,List.length_cons]
  exact (h.two x hx hu).attach (h.batch hw)
    (by cases e <;> simp only [cost,if_true,Bool.false_eq_true,if_false] <;> omega)

theorem Table.odd (h : Table p z e b) (n : ℕ) :
    Budget (cost e (2*n+1)+b) (unmarked p z (2*n+1)) := by
  rcases PathPairs.odd n with ⟨w,hw,hl,hr⟩|⟨x,w,hx,hu,hw,hl,hr⟩
  · rw [unmarked,hr,← hl,batch_plus]
    have hh : Block 2 (Avoid.step p) := ⟨step_kernel _,single_condition p⟩
    apply hh.attach (h.batch hw)
    have := h.one
    cases e <;> simp only [cost,if_true,Bool.false_eq_true,if_false] at * <;> omega
  rw [unmarked,hr,show n=(x::w).length by simp [hl],batch_plus,Dimer.batch,
    ← Length.assoc,List.length_cons]
  exact (h.three x hx hu).attach (h.batch hw)
    (by cases e <;> simp only [cost,if_true,Bool.false_eq_true,if_false] <;> omega)

end PathLine

end Patterns.Weighted.AxisFlow
