import Patterns.AxisFlowPathLineTriangle

/-!
# Newton bounds for the three types of blocks

A pair of spectral parameters uses four slots. An extra parameter uses two slots or three with the single step of an odd path.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length Avoid Dimer PathSpectrum RowNewton

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

def cost (heavy : Bool) (n : ℕ) : ℕ := if heavy then 2*n else n

structure Table (p : ℕ) (z : ℝ) (heavy : Bool) (b : ℕ) : Prop where
  one : 2 ≤ cost heavy 1+b
  two : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Block (cost heavy 2+b) (pair p (x*z))
  three : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → Block (cost heavy 3+b) (Avoid.step p ⊛ pair p (x*z))
  four : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 5 →
    Block (cost heavy 4) (pair p (x*z) ⊛ pair p (y*z))

theorem table_of_grid {u v w : ℤ} (hz : 0 ≤ z)
    (h₀ : 2 ≤ cost e 1+b) (ht : 4 ≤ cost e 3+b)
    (h₂ : 0 < u) (h₃ : 0 < v) (h₄ : 0 < w)
    (hu : z ≤ (u:ℝ)) (hv : 2*z ≤ (v:ℝ)) (hw : 5*z ≤ 2*(w:ℝ))
    (h : RowGrid.Valid p 2 (cost e 2+b) (Grid.two 0 u))
    (h' : RowGrid.Valid p 3 4 (Grid.two 0 v))
    (h'' : RowGrid.Valid p 4 (cost e 4) (PathGrid.triangle w)) : Table p z e b := by
  refine ⟨h₀,?_,?_,?_⟩
  · intro x hx ha
    exact cone_block (by decide) h (two_plain h₂ (mul_nonneg hx hz)
      (by linarith only [hu,mul_le_mul_of_nonneg_right ha hz]))
  · intro x hx ha
    have hh := cone_block (by decide) h' (triple_between p h₃ (mul_nonneg hx hz)
      (by linarith only [hv,mul_le_mul_of_nonneg_right ha hz]))
    exact ⟨hh.1,hh.2.increase (Or.inr hh.1) ht⟩
  intro x y hx hy ha
  exact cone_block (by decide) h'' (envelope h₄ (mul_nonneg hx hz) (mul_nonneg hy hz)
    (by linarith only [hw,mul_le_mul_of_nonneg_right ha hz]))

end PathLine

end Patterns.Weighted.AxisFlow
