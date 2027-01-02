import Patterns.AxisFlowRowGridFour
import Patterns.AxisFlowRowDelta
import Patterns.DimerConeOrder

/-!
# The two-length comparison for a cone of blocks

At positive lengths the integer formula is the mixed
term of the real inequality. The zero at the origin
handles both the initial lag and the empty prefix.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def mixed (s i j : ℕ) (F G : Coeffs) : ℝ :=
  let x := unitPart ⊛ F
  let y := unitPart ⊛ G
  2*(s:ℝ)*((F (i+1)*y (j+1)+G (i+1)*x (j+1))-
    (F (j+1)*y (i+1)+G (j+1)*x (i+1)))-
    ((j:ℝ)-i-1)*(F (i+1)*G j+G (i+1)*F j)-
    ((j:ℝ)-i+1)*(F i*G (j+1)+G i*F (j+1))

theorem mixed_eq (s i j : ℕ) (hf : F 0=0) :
    mixed s i j F F=2*test s F (i+1) (j+1) := by
  rw [test_form s hf]
  simp only [mixed,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

theorem mixed_nonneg {us : List Grid.Corner} (hh : 1 ≤ h)
    (ok : RowGrid.Valid p h s us) (hf : Cone p h h us F) (hij : i ≤ j) :
    0 ≤ mixed s i j F F := by
  apply hf.polar hf (mixed s i j)
  · intros; unfold mixed; ring
  · intros; simp only [mixed,Length.add_right,Pi.add_apply]; ring
  · intros; simp only [mixed,right_scale,Pi.smul_apply,smul_eq_mul]; ring
  intro u hu v hv
  have ht : (0:ℝ) ≤ (RowGrid.curve p h s u v i j:ℝ) := by
    exact_mod_cast (ok u hu v hv).2 i j hij
  simp only [mixed,corner_extra,corner_eq _ _ _ hh,corner_eq _ _ _ (show 1 ≤ h+1 by omega)]
  push_cast [RowGrid.curve] at ht
  exact ht

theorem cone_condition {us : List Grid.Corner} (hh : 1 ≤ h)
    (ok : RowGrid.Valid p h s us) (hf : Cone p h h us F) : Condition s F := by
  have hz := hf.free.zero hh
  intro i j hij
  cases i with
  | zero =>
    have he : (unitPart ⊛ F) 0=0 := by simp [convolve,unitPart]
    simp [test_form s hz,hz,he]
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have ht := mixed_nonneg hh ok hf (show i ≤ j by omega)
      rw [mixed_eq s i j hz] at ht
      exact nonneg_of_mul_nonneg_right ht (by norm_num)

theorem cone_kernel {us : List Grid.Corner} (hh : 1 ≤ h)
    (ok : RowGrid.Valid p h s us) (hf : Cone p h h us F) : Kernel F := by
  apply monotone_kernel (hf.free.monotone hh) (hf.free.zero hh)
  intro t _
  have he := hf.polar hf (localMinor t)
    (by intros; unfold localMinor; ring)
    (by intros; simp only [localMinor,Pi.add_apply]; ring)
    (by intros; simp only [localMinor,Pi.smul_apply,smul_eq_mul]; ring)
    (by
      intro u hu v hv
      have ht : (0:ℝ) ≤ (Grid.turn h h u v p t:ℝ) := by
        exact_mod_cast (ok u hu v hv).1 t
      simp only [localMinor,corner_eq _ _ _ hh]
      push_cast [Grid.turn] at ht
      exact ht)
  unfold localMinor at he
  linarith only [he]

end RowNewton

end Patterns.Weighted.AxisFlow
