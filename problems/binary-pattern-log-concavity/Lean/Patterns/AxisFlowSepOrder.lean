import Patterns.AxisFlowTransportFirstWindow

/-!
# Length comparisons with a one-step exception

An ordinary tile uses at least two positions. For this comparison
the order of two consecutive lengths is therefore unnecessary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def Apart (F G : Coeffs) : Prop :=
  ∀ i j : ℕ, i+2 ≤ j → F j*G i ≤ F i*G j

def ApartRows (m : Model Z) (p : ℕ) : Prop :=
  ∀ c i : ℕ, Apart (tiles m p c i) (tiles m p c (i+1))

theorem apart_of_order (hh : Precedes F G) : Apart F G :=
  fun i j h => hh i j (by omega)

theorem apart_of_regular (he : RegularPairs p m.z) : ApartRows m p :=
  fun c i => apart_of_order (tile_order he c i)

theorem Apart.step_peak (hh : Apart F G) (p n : ℕ) :
    F n*(Avoid.step p ⊛ G) n ≤ (Avoid.step p ⊛ F) n*G n := by
  simp only [convolve,mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have hn := mem_range.mp hi
  rcases (show i=0 ∨ i=1 ∨ 2 ≤ i by omega) with h|h|h
  · subst i
    simp only [(step_kernel p).zero,zero_mul,mul_zero,le_refl]
  · subst i
    have hx : Avoid.step p 1 = 0 := by simpa using step_value p 0
    simp [hx]
  rw [mul_left_comm,mul_assoc (Avoid.step p i)]
  exact mul_le_mul_of_nonneg_left (hh (n-i) n (by omega)) ((step_kernel p).nn i)

end Patterns.Weighted.AxisFlow
