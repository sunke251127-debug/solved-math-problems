import Patterns.AxisFlowBiEven

/-!
# Reserving exactly one cubic term

A product containing a cubic layer absorbs every remaining quadratic
power. Separate terms with at most one cubic factor, keeping the
multiplicity in the linear term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

namespace Bi

variable {i j k h m n p a b c d e l u v r s t : ℕ} {x y z w : ℝ}
  {A B F G K L R S T : Series} {f g : Coeffs}

local infixr:67 " ⊛ " => convolve

def core : Series := jump+cubic

def firstTwo (n : ℕ) : Series :=
  jump^(n+1)+((n+1:ℕ):Series)*cubic*jump^n

theorem stable_cubic_jump (m : ℕ) : Stable (cubic*jump^m) := by
  rw [cubic,show 2*together*layer 2*jump^m = 2*layer 2*(together*jump^m) by ring]
  exact (stable_two.mul (stable_layer 2)).mul (stable_twinned m)

theorem stable_reserve (m : ℕ) : Stable (((m+1:ℕ):Series)*cubic*jump^m) := by
  rw [mul_assoc]
  exact (Stable.nat _).mul (stable_cubic_jump m)

theorem stable_core_step (hs : ∀ a : ℕ, Stable (S*jump^a)) (m : ℕ) :
    Stable (S*core*jump^m) := by
  rw [core,show S*(jump+cubic)*jump^m=S*jump^(m+1)+S*jump^m*cubic by
    rw [pow_succ]; ring]
  exact (hs _).add ((hs _).mul stable_cubic)

theorem stable_double (n m : ℕ) :
    Stable (((n+1:ℕ):Series)*cubic^2*jump^n*jump^m) := by
  rw [show ((n+1:ℕ):Series)*cubic^2*jump^n*jump^m =
      ((n+1:ℕ):Series)*cubic*(cubic*jump^(n+m)) by rw [pow_add]; ring]
  exact ((Stable.nat _).mul stable_cubic).mul (stable_cubic_jump _)

theorem core_tail (n : ℕ) :
    ∃ S : Series, (∀ m : ℕ, Stable (S*jump^m)) ∧ core^(n+1)=firstTwo n+S := by
  induction n with
  | zero =>
    refine ⟨0,fun m => ?_,?_⟩
    · rw [zero_mul]; exact Stable.zero
    simp [core,firstTwo]
  | succ n ih =>
    obtain ⟨S,hs,he⟩ := ih
    refine ⟨S*core+((n+1:ℕ):Series)*cubic^2*jump^n,fun m => ?_,?_⟩
    · rw [add_mul]
      exact (stable_core_step hs m).add (stable_double n m)
    rw [pow_succ core (n+1),he]
    simp only [firstTwo,core,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

end Bi

end Patterns.Weighted.AxisFlow
