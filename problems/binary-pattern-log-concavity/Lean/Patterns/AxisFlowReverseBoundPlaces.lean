import Patterns.AxisFlowSevenThree

/-!
# Two positions for each extra bounded part

In the reverse direction the number of unpaired bounded
parts can be positive only when the placement factor saves
at least two positions per such part. The placement then
absorbs both copies of the rate factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace ReverseBound

theorem places (F : PairFrame p k s r w i j) (hr : 2*i ≤ r) :
    let b := SlotDelay.spare (r-2*i) (w-2*j) (i-j)
    b=0 ∨ r-i+1+2*b ≤ w-j := by
  have hj := F.lt
  have hw := F.near'
  dsimp only [SlotDelay.spare,SlotDelay.gates]
  omega

theorem one_factor (hl : 0 < L) (he : C ≤ L) (hn : 0 ≤ x) :
    C*(1+x/L) ≤ C+x := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hn]

theorem cancel (hl : 0 < L) (he : D ≤ L) (hu : 0 ≤ U) (hy : U ≤ Y)
    (hd : 0 ≤ D) (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+2*x ≤ D) (hx : 0 ≤ x) :
    C*U*(1+x/L)^2 ≤ D*Y := by
  rcases ha with rfl|ha
  · simpa using ht
  have hh : C*(1+x/L)^2 ≤ D := by
    rw [sq,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right (one_factor hl (by linarith only [ha,hx,he]) hx)
      (by positivity))
    exact (one_factor hl (by linarith only [ha,hx,he]) hx).trans (by linarith only [ha])
  rw [mul_right_comm]
  exact mul_le_mul hh hy hu hd

theorem cross (hx : 0 < X) (hl : 0 < L) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hy : U ≤ Y) (hc : 0 ≤ C) (he : D ≤ L)
    (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+2*x ≤ D) (hn : 0 ≤ x)
    (hh : B ≤ (1+x/L)^2*A) (hr : 0 ≤ A) :
    C*(U*B) ≤ Y/X*(X*A*D) := by
  have h₁ := cancel hl he hu hy hd ht ha hn
  rw [show Y/X*(X*A*D)=D*Y*A by field_simp]
  linarith only [mul_le_mul_of_nonneg_right h₁ hr,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc hu)]

end ReverseBound

end Patterns.Weighted.AxisFlow
