import Patterns.AxisFlowPackCoordinates
import Patterns.AxisFlowPackInput

/-!
# A difference of two squares

Write M and R for the two affine functions of t. The
cubic is level * M^2 - (R - tail * M)^2. This identity
does not require any positivity assumptions.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset

variable {p : ℕ} {g x y u z t e a b w k d m r l : ℝ}

def energy (p : ℕ) (u y : ℝ) :=
  ((512*((p:ℝ)+2)^2-1)*u+(2048*((p:ℝ)+1)-1)*y)*u

def offset (p : ℕ) (u y : ℝ) :=
  2*(p:ℝ)*u*whole p u y-(((p:ℝ)+2)*u+2*y)*tail p u y

def scale (p : ℕ) (u y : ℝ) := 2048*(p:ℝ)*p*(u*u)*whole p u y

def firstTerm (p : ℕ) (u y t : ℝ) :=
  let w := tail p u y
  let v := offset p u y
  energy p u y*(w*w)+512*(v*v)+t*(energy p u y*activity p u y)

def secondTerm (p : ℕ) (u y t : ℝ) :=
  let w := tail p u y
  scale p u y*(w*w)+t*(scale p u y*activity p u y)

theorem difference (w k a f r s t : ℝ) :
    valueAt (cubic 2 w k a f r s) t =
    (w^2+t*k)*(a+t*f)^2 - (r+t*s-w*(a+t*f))^2 := by
  rw [cubic_formula]
  ring

theorem form_eq (p : ℕ) (u y t : ℝ) :
    valueAt (form p u y) t = level p u y t*firstTerm p u y t^2 -
      (secondTerm p u y t-tail p u y*firstTerm p u y t)^2 := by
  have h₁ : 1 ≤ 512*(p+2)^2 := Nat.succ_le_of_lt (by positivity)
  have h₂ : 1 ≤ 2048*(p+1) := Nat.succ_le_of_lt (by positivity)
  dsimp only [form,build]
  rw [Nat.cast_sub h₁,Nat.cast_sub h₂]
  push_cast
  rw [difference] <;> rfl

end Packed
end Patterns.Weighted.AxisFlow
