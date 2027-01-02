import Patterns.AxisFlowPackArithmetic

/-!
# Constants and variables for the integer evaluation

Each variable has an explicit projection for evaluation at real
points. Its integer evaluation is a single power of two with
the bit position determined by the mixed-base index.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

namespace Packed

def numeral : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => ((n+2:ℕ):ℝ)

theorem numeral_eq (n : ℕ) : numeral n = n := by
  match n with
  | 0 => simp [numeral]
  | 1 => simp [numeral]
  | n+2 => rfl

instance (n : ℕ) : OfNat Term n where
  ofNat := {
    value := fun _ => numeral n
    code := fun _ _ => n
    mass := n
    degree := 0
    valid := by
      refine ⟨Unit,inferInstance,fun _ => 0,fun _ => (n:ℤ),fun _ => le_rfl,?_,?_,?_⟩
      · simp
      · intro k d
        simp [index]
      · intro x
        simp [monomial,numeral_eq]
  }

def variableAt (u : Powers) (v : FourVars → ℝ) (h : ∀ x, v x = monomial x u) : Term where
  value := v
  code := fun k d => ((1:ℕ) <<< ((k+1)*index d u) : ℕ)
  mass := 1
  degree := u
  valid := by
    refine ⟨Unit,inferInstance,fun _ => u,fun _ => (1:ℤ),fun _ => le_rfl,?_,?_,?_⟩
    · simp
    · intro k d
      simp [Nat.shiftLeft_eq,pow_mul,base]
    · intro x
      simp [h]

def varA : Term := variableAt (1,0,0,0) (fun x => x.1) (by simp [monomial])
def varB : Term := variableAt (0,1,0,0) (fun x => x.2.1) (by simp [monomial])
def varC : Term := variableAt (0,0,1,0) (fun x => x.2.2.1) (by simp [monomial])
def varD : Term := variableAt (0,0,0,1) (fun x => x.2.2.2) (by simp [monomial])

end Packed

end Patterns.Weighted.AxisFlow
