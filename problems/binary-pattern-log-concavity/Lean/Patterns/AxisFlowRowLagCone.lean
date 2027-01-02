import Patterns.AxisFlowRowLagPolar

/-!
# Both tests for a real block

At least two free slots force the first two entries
to vanish. The adjacent comparison can then start
at length two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem adjacent_kernel {us : List Grid.Corner} (hh : 1 ≤ h) (hp : 5 ≤ p)
    (ok : LagGrid.Valid h s us) (hf : Cone p h h us F) : Kernel F := by
  apply monotone_kernel (hf.free.monotone hh) (hf.free.zero hh)
  intro t hl
  have he := hf.polar hf (localMinor t)
    (by intros; unfold localMinor; ring)
    (by intros; simp only [localMinor,Pi.add_apply]; ring)
    (by intros; simp only [localMinor,Pi.smul_apply,smul_eq_mul]; ring)
    (by
      intro u hu v hv
      have ht : (0:ℝ) ≤ (Grid.turn h h u v p t:ℝ) := by
        exact_mod_cast (ok u hu v hv _ _ hp hl).1
      simp only [localMinor,corner_eq _ _ _ hh]
      push_cast [Grid.turn] at ht
      exact ht)
  unfold localMinor at he
  linarith only [he]

theorem free_first (hf : Free h F) (hh : 2 ≤ h) : F 1=0 := by
  rcases (hf.nn 1).eq_or_lt with he|hp
  · exact he.symm
  have ht := hf.upper hp
  have hx : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have hu : 0 ≤ Dimer.available h F 1 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (convolve_nn unit_kernel.nn hf.nn _)) hp.le
  rw [Nat.cast_one] at ht
  linarith only [ht,hx,hu]

theorem adjacent_ready {us : List Grid.Corner} (hh : 2 ≤ h) (hp : 5 ≤ p)
    (ok : LagGrid.Valid h s us) (hf : Cone p h h us F) :
    Kernel F ∧ Condition s F := by
  have hl : 1 ≤ h := by omega
  have hk := adjacent_kernel hl hp ok hf
  exact ⟨hk,(adjacent_cone hl hp ok hf).condition hk (hf.free.monotone hl) (free_first hf.free hh)⟩

end RowNewton

end Patterns.Weighted.AxisFlow
