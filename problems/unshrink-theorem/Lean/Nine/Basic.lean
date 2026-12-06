import Mathlib.Data.List.Permutation
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Nine

/-- Each weight occurs in exactly one group, with multiplicity preserved. -/
def Partition (ws ts : List Nat) : Prop :=
  ∃ gs : List (List Nat), gs.flatten.Perm ws ∧ gs.map List.sum = ts

/-- The first m positive odd integers, in descending order. -/
def odds : Nat → List Nat
  | 0 => []
  | m + 1 => (2*m+1) :: odds m

def CoreCase (m : Nat) : Prop :=
  ∀ ts : List Nat, ts.length = 9 → ts.Pairwise (· ≤ ·) →
    (∀ a ∈ ts, 78 ≤ a ∧ a ≤ 2*m+76) → ts.sum = m*m → Partition (odds m) ts

end Nine
