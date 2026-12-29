import Patterns.AxisFlowSixSpreadForm

/-!
# The two choices before time 3q

Use the stronger rate when the selected cone requires it. The extra parameter in the polynomial is one of four natural numbers.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixSpread

theorem short (hs : 1 ≤ s) (hk : k ≤ s) (hu : s ≤ k+1)
    (hj : j ≤ k+1) (hq : 1 ≤ q) (hd : 1 ≤ d) (hr : q+1 ≤ s)
    (ht : t < 3*q) (hl : 0 ≤ L) (hv : L ≤ (t:ℝ)+2*d+1)
    (h₁ : k ≤ q+2*(j+d)+1) (h₂ : q+2*(j+d) ≤ k+1) :
    ∃ early : Bool, (early → t+4*d ≤ s+q) ∧
      let Y := SixCheck.factor early s q d t
      25/24*(Y-1)^2 ≤ limit k s q (q+(j+d)) t (j+d) j L*Y := by
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show q+2*(j+d) ≤ s+1 by omega)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hd
  rcases SixCheck.covered (y:=j) (z:=z) (by omega : e ≤ 3)
      (by omega : t ≤ 3*x+2) with h|⟨h,h'⟩
  · refine ⟨false,by simp,from_form false hs hk hu hj hq hd hr (by simp) hl hv he ?_⟩
    simpa only [SixCheck.region,Nat.cast_add,Nat.cast_one] using h
  have ha : t+4*(1+z) ≤ s+(1+x) := by omega
  refine ⟨true,fun _ => ha,from_form true hs hk hu hj hq hd hr (fun _ => ha) hl hv he ?_⟩
  simpa only [SixCheck.region,Nat.cast_add,Nat.cast_one] using h'

end SixSpread

end Patterns.Weighted.AxisFlow
