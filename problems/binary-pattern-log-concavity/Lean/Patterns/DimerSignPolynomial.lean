import Patterns.DimerSignMultiply
import Patterns.DimerSignFrame

/-!
# The determinant as one polynomial of bounded degree

Use r as the common evaluation cutoff. Both products have total
degree at most r, although the right tiling length is r+1.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

def Frame.value (p : Frame) (z : ℝ) := evaluate p.r p.mid z
def Frame.lo (p : Frame) (z : ℝ) := evaluate p.r p.left z
def Frame.hi (p : Frame) (z : ℝ) := evaluate p.r p.right z

def Frame.determinant (p : Frame) (z : ℝ) :=
  p.value z ^ 2 - p.lo z * p.hi z

theorem Frame.supported (p : Frame) {s : ℕ} {a : ℤ}
    (ha : a ≤ (p.r:ℤ)+1) : Supported (block p.N s a p.e) p.r := by
  intro i hi
  have := block_bounds hi
  have := p.positive
  omega

theorem Frame.polynomial (p : Frame) (z : ℝ) :
    p.determinant z = evaluate p.r p.coefficient z := by
  have hm : Supported p.mid p.r := p.supported (s:=p.s+1) (show (p.r:ℤ) ≤ p.r+1 by omega)
  have hl : Supported p.left p.r := p.supported (s:=p.s) (show (p.r:ℤ)-1 ≤ p.r+1 by omega)
  have hr : Supported p.right p.r := p.supported (s:=p.s+2) (show (p.r:ℤ)+1 ≤ p.r+1 by omega)
  have h₁ (i j : ℤ) (hi : p.mid i ≠ 0) (hj : p.mid j ≠ 0) : i+j ≤ p.r := by
    unfold Frame.mid at hi hj
    have := (block_bounds hi).2
    have := (block_bounds hj).2
    omega
  have h₂ (i j : ℤ) (hi : p.left i ≠ 0) (hj : p.right j ≠ 0) : i+j ≤ p.r := by
    unfold Frame.left at hi
    unfold Frame.right at hj
    have := (block_bounds hi).2
    have := (block_bounds hj).2
    omega
  rw [Frame.determinant,Frame.value,Frame.lo,Frame.hi,sq,multiply hm hm h₁,
    multiply hl hr h₂]
  unfold evaluate
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_mul]
  rfl

end Patterns.Weighted.DimerSign
