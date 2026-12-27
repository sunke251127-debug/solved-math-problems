import Patterns.AxisFlowPhaseMixture

/-!
# Selecting the root closest to one

Use the two roots in the frame that moves at the
saddle speed. Their distances from one have a
large sum and a small product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem phase_sqrt (X : ℂ) : ∃ Y : ℂ, Y^2=X := by
  by_cases hx : X=0
  · exact ⟨0,by simp [hx]⟩
  exact ⟨Complex.exp (Complex.log X/2),by
    rw [sq,← Complex.exp_add,add_halves,Complex.exp_log hx]⟩

theorem phase_pair (X Y : ℂ) :
    ∃ A B : ℂ, X=A+B ∧ Y= -(A*B) ∧ ‖A-1‖ ≤ ‖B-1‖ := by
  obtain ⟨D,hd⟩ := phase_sqrt (X^2+4*Y)
  let U := (X+D)/2
  let V := (X-D)/2
  have hs : X=U+V := by dsimp [U,V]; ring
  have hz : Y= -(U*V) := by
    dsimp [U,V]
    linear_combination -1/4*hd
  rcases le_total ‖U-1‖ ‖V-1‖ with h|h
  · exact ⟨U,V,hs,hz,h⟩
  exact ⟨V,U,by rw [add_comm]; exact hs,by rw [mul_comm]; exact hz,h⟩

structure PhasePair (p : ℕ) (x e t : ℝ) (A B : ℂ) : Prop where
  lin : phaseLinear p x e t = A+B
  const : phaseConstant p x e t = -(A*B)
  closest : ‖A-1‖ ≤ ‖B-1‖

theorem phase_roots (p : ℕ) (x e t : ℝ) : ∃ A B, PhasePair p x e t A B := by
  obtain ⟨A,B,hs,hz,he⟩ := phase_pair (phaseLinear p x e t) (phaseConstant p x e t)
  exact ⟨A,B,hs,hz,he⟩

theorem PhasePair.sum (h : PhasePair p x e t A B) (hp : 0 < p) (hx : 0 < x)
    (hu : x < 1) (he : 0 < e) (hf : e < 1) :
    1+waveRatio e ≤ ‖A-1‖+‖B-1‖ := by
  have hh := norm_add_le (A-1) (B-1)
  rw [show A-1+(B-1) = (A+B)-2 by ring,← h.lin,norm_sub_rev] at hh
  have hl := norm_sub_norm_le (2:ℂ) (phaseLinear p x e t)
  rw [Complex.norm_two] at hl
  linarith only [hh,hl,phase_linear_le hp hx hu he hf t]

theorem PhasePair.product (h : PhasePair p x e t A B) (hp : 0 < p) (hx : 0 < x)
    (hu : x < 1) (he : 0 < e) (hf : e < 1) :
    ‖A-1‖*‖B-1‖ ≤ (1+waveRatio e)*(t^2*Density.spread p x e)/2 := by
  rw [← norm_mul,show (A-1)*(B-1) = -(A+B+ -(A*B)-1) by ring,
    norm_neg,← h.lin,← h.const]
  exact phase_centered hp hx hu he hf t

end Patterns.Weighted.AxisFlow
