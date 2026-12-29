import Patterns.AxisFlowFarExclude

/-!
# A cubic minorant for binomial coefficients

Use backward differences at one fixed integer.
The third difference is increasing. This makes
the cubic a lower bound on either side of the
expansion point.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highChoose (n s : ℕ) : ℝ := n.choose s

def highCubic (A B C D t : ℝ) :=
  A-t*B+t*(t-1)/2*C-t*(t-1)*(t-2)/6*D

def highError (n s i : ℕ) :=
  highChoose (i+3) (s+3)-highCubic
    (highChoose (n+3) (s+3)) (highChoose (n+2) (s+2))
    (highChoose (n+1) (s+1)) (highChoose n s) ((n:ℝ)-i)

def highFirst (n s i : ℕ) :=
  highChoose (i+2) (s+2)-(highChoose (n+2) (s+2)-
    ((n:ℝ)-i)*highChoose (n+1) (s+1)+((n:ℝ)-i)*((n:ℝ)-i-1)/2*highChoose n s)

def highSecond (n s i : ℕ) :=
  highChoose (i+1) (s+1)-(highChoose (n+1) (s+1)-((n:ℝ)-i)*highChoose n s)

theorem high_pascal (n s : ℕ) :
    highChoose (n+1) (s+1) = highChoose n s+highChoose n (s+1) := by
  unfold highChoose
  rw [Nat.choose_succ_succ',Nat.cast_add]

theorem high_steps (n s i : ℕ) :
    highError n s (i+1) = highError n s i+highFirst n s (i+1) ∧
    highFirst n s (i+1) = highFirst n s i+highSecond n s (i+1) ∧
    highSecond n s (i+1) = highSecond n s i+(highChoose (i+1) s-highChoose n s) := by
  refine ⟨?_,?_,?_⟩
  · unfold highError highCubic highFirst
    rw [show highChoose (i+1+3) (s+3) = highChoose (i+1+2) (s+2)+highChoose (i+3) (s+3)
      from high_pascal (i+3) (s+2)]
    push_cast
    ring
  · unfold highFirst highSecond
    rw [show highChoose (i+1+2) (s+2) = highChoose (i+1+1) (s+1)+highChoose (i+2) (s+2)
      from high_pascal (i+2) (s+1)]
    push_cast
    ring
  unfold highSecond
  rw [high_pascal (i+1) s]
  push_cast
  ring

end Patterns.Weighted.AxisFlow
