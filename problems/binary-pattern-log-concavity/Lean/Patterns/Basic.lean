import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Patterns

/-- Tilings of length `r` by `m` tiles of sizes one and two. -/
def T (r m : ℕ) : ℕ := if m ≤ r then m.choose (r - m) else 0

/-- The two-index extension of the run-counting formula. -/
def M (n r s : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), T r m * (n - m).choose s

end Patterns
