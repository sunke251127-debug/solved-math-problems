import Patterns.AxisFlowLooseShifts

/-!
# Slack estimates down to width five

Keep the width minus two until the last step.
The two omitted positions cover the extra
summands in the upper reserve estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {P K J p k s n a b i j q w u v t d r M : ℕ} {c : Center} {z x y A B L S X T R : ℝ}

theorem loose_near (hp : 5 ≤ p) (hd : d ≤ 3)
    (he : v+3 ≤ u+d*(p-2)) (h : 7*u < 2*v+11) :
    5*(u+(p-4)) ≤ 11*p ∧ v+2 ≤ 5*p := by
  have := Nat.mul_le_mul_right (p-2) hd
  omega

theorem loose_far (hp : 5 ≤ p) (hd : 4 ≤ d) (hs : 2*d ≤ s+1)
    (he : v+3 ≤ u+d*(p-2)) (hf : u+d*(p-2) ≤ v+5) (h : 7*u < 2*v+11) :
    p-4 ≤ v ∧ 51*u+26*(p-4) ≤ 25*(v-(p-4)) ∧
    25*((v-(p-4))+(s+1)+1) ≤ 18*p*(s+1+1) := by
  have hh := Nat.mul_le_mul_right (p-2) hd
  have hn : 10*v ≤ 7*((s+1)*(p-2)) := by
    have hl := Nat.mul_le_mul_right (p-2) hs
    rw [Nat.mul_assoc] at hl
    omega
  refine ⟨by omega,?_,?_⟩
  · by_cases h₅ : p=5
    · by_cases hu : u ≤ 4 <;> omega
    omega
  have heq : (s+1)*(p-2)+(s+1)*2=(s+1)*p := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 2 ≤ p)]
  have hu : v-(p-4) ≤ v := Nat.sub_le v _
  nlinarith only [heq,hn,hu,Nat.zero_le s,hp,Nat.zero_le (p*s)]

end Patterns.Weighted.AxisFlow
