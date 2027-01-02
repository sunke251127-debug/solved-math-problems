import Patterns.AxisFlowSixWindowLoss

/-!
# The first five terms in the previous-hit coefficient

The two supplementary gates give weights 5, 4, 3, 2, 1. Clear each ratio once.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixWindow

def num (x C E D : ℝ) : ℝ :=
  let a := C
  let b := a*(C+E)
  let c := b*(C+2*E)
  let f := c*(C+3*E)
  let u := 5*(D*(x+1))+4*a
  let v := u*(D*(x+2))+3*b
  let w := v*(D*(x+3))+2*c
  w*(D*(x+4))+f

def den (x D : ℝ) : ℝ := D*(x+1)*(D*(x+2))*(D*(x+3))*(D*(x+4))

theorem chain {a b c₀ d e : ℝ} (ht : 0 ≤ x) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hd : 0 ≤ D) (h₁ : C*a ≤ D*(x+1)*b) (h₂ : (C+E)*b ≤ D*(x+2)*c₀)
    (h₃ : (C+2*E)*c₀ ≤ D*(x+3)*d) (h₄ : (C+3*E)*d ≤ D*(x+4)*e) :
    num x C E D*a ≤ den x D*(5*a+4*b+3*c₀+2*d+e) := by
  have h₀ : (5*(D*(x+1))+4*C)*a ≤ D*(x+1)*(5*a+4*b) := by linarith only [h₁]
  have h' := Seven.extend h₁ h₀ h₂ (by positivity) (by positivity) (by positivity) (by norm_num : (0:ℝ) ≤ 3)
  have h'' := Seven.extend h'.1 h'.2 h₃ (by positivity) (by positivity) (by positivity)
    (by norm_num : (0:ℝ) ≤ 2)
  have h''' := Seven.extend h''.1 h''.2 h₄ (by positivity) (by positivity) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1)
  simpa only [one_mul,num,den] using h'''.2

theorem five (s q t : ℕ) :
    5*boxes 6 s q t+4*boxes 6 s q (t+1)+3*boxes 6 s q (t+2)+
      2*boxes 6 s q (t+3)+boxes 6 s q (t+4) ≤
        prevRate 6 s q t*boxes 6 s q t := by
  rw [prev_rate_mul (by decide : 1 ≤ 6)]
  refine le_trans (le_of_eq ?_) (tail_two (by decide : 4 < 6) s q t)
  norm_num [hitPile,boxTail,convolve,sum_range_succ,boxes,Nat.choose]
  ring

end SixWindow

end Patterns.Weighted.AxisFlow
