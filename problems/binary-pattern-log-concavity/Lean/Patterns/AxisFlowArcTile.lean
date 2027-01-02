import Patterns.AxisFlowArcFree

/-!
# One input for the two markings

The second recurrence counts a marked dimer and
a real multiple of the length. It is polynomial in
the two marking parameters and uses no division by
the ordinary-step weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V : ℂ} {f g : ℕ → ℝ} {F H : ℂ → ℂ}

def arcStep (p : ℕ) (X : ℂ) := ∑ j ∈ range p, X^(j+1)

def arcCost (p : ℕ) (X : ℂ) := ∑ j ∈ range p, (j+1:ℂ)*X^(j+1)

def arcTile (p : ℕ) (z : ℝ) (X : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => arcStep p X
  | i+2 => arcStep p X*arcTile p z X (i+1) + (z:ℂ)*X^p*arcTile p z X i

def arcMark (p : ℕ) (z t u : ℝ) (X : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => (t:ℂ)*arcCost p X
  | i+2 =>
    (t:ℂ)*arcCost p X*arcTile p z X (i+1) + arcStep p X*arcMark p z t u X (i+1) +
      ((u:ℂ)+(z:ℂ)*t*p)*X^p*arcTile p z X i + (z:ℂ)*X^p*arcMark p z t u X i

theorem free_shift (s a b : ℕ) (X : ℂ) :
    arcFree s (a+b) X = arcFree s a X*X^b := by
  rw [arcFree,arcFree,show a+b+s=a+s+b by omega,pow_add X (a+s)]
  ring

theorem rate_shift (s a b : ℕ) (X : ℂ) :
    freeRate s (a+b) X = freeRate s a X+b := by
  unfold freeRate
  push_cast
  ring

theorem step_sum (s a p : ℕ) (X U : ℂ) :
    (∑ j ∈ range p, arcFree s (a+j+1) X*U) =
      arcFree s a X*(arcStep p X*U) := by
  rw [arcStep,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_assoc,free_shift,mul_assoc]

theorem step_mark (s a p : ℕ) (t : ℝ) (X U V : ℂ) :
    (∑ j ∈ range p, arcFree s (a+j+1) X*((t:ℂ)*freeRate s (a+j+1) X*U+V)) =
      arcFree s a X*((t:ℂ)*freeRate s a X*(arcStep p X*U)+
        ((t:ℂ)*arcCost p X*U+arcStep p X*V)) := by
  unfold arcCost arcStep
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_assoc,free_shift,rate_shift]
  push_cast
  ring

end Patterns.Weighted.AxisFlow
