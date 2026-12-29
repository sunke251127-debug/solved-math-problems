import Patterns.AxisFlowSevenUnit

/-!
# Polynomial forms for the six retained coefficients

At step i the growth ratio has lower bound (H + Ji) / (D(t+i+1)).
Clear the five denominators at once. The successive terms of the
lower bound occur with multiplicities six down to one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Seven

def sixDen {α : Type} [Add α] [Mul α] [∀ n, OfNat α n] (t D : α) : α :=
  D*(t+1)*(D*(t+2))*(D*(t+3))*(D*(t+4))*(D*(t+5))

def sixNum {α : Type} [Add α] [Mul α] [∀ n, OfNat α n] (t H J D : α) : α :=
  let h₁ := H
  let h₂ := h₁*(H+J)
  let h₃ := h₂*(H+2*J)
  let h₄ := h₃*(H+3*J)
  let h₅ := h₄*(H+4*J)
  let w₁ := 6*(D*(t+1))+5*h₁
  let w₂ := w₁*(D*(t+2))+4*h₂
  let w₃ := w₂*(D*(t+3))+3*h₃
  let w₄ := w₃*(D*(t+4))+2*h₄
  w₄*(D*(t+5))+h₅

def margin {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n]
    (X t h H J D f g : α) : α :=
  16*f*g*h*h*sixNum t H J D-675*(X+1)*(X+1)*(f-g)*(f-g)*sixDen t D

def unitTest {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n] (X t : α) : α :=
  margin X t 5 (8*X+7*t+8) 7 8
    ((X-1)*(2*X+10)*(t+5)*(t+6)) ((X+1)*(2*X+9)*(t+1)*(t+2))

def earlyTest {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n] (X t h : α) : α :=
  margin X t h (19*X+20*t+21) 20 20
    (10*(X+1)*(t+h+1)*(t+h+2)) ((10*(X+1)+7*h)*(t+1)*(t+2))

def middleTest {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n] (X t h : α) : α :=
  margin X t h (19*X+20*t+21) 20 20
    (5*(X-1)*(t+h+1)*(t+h+2)) ((5*(X-1)+2*h)*(t+1)*(t+2))

def lateTest {α : Type} [Add α] [Mul α] [Sub α] [∀ n, OfNat α n] (X t h : α) : α :=
  margin X t h (8*X+7*t+8) 7 8
    (5*(X-1)*(t+h+1)*(t+h+2)) ((5*(X-1)+2*h)*(t+1)*(t+2))

end Seven

end Patterns.Weighted.AxisFlow
