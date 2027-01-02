import Patterns.PermanentData

/-!
# Integer data for the permanent lines

The three integers a, b, d give the gap (a-bz)/d. The score
assigned as a comparison is at most the maximum of the original
score and the first retained odd score.
-/

noncomputable section
namespace Patterns.Weighted.Champion
open Permanent Recovery

def four (T b : ℕ) := (T+1)*(T+2)*(b+1)*(b+2)

def lost (T b : ℕ) := T*(T-1)*b*(b-1)

def a (p k : ℕ) (u : Bool) :=
  let T := size k u
  let w := p-3
  (k+1)*(four T w-lost T w)*rising T w

def b (p k : ℕ) (u v : Bool) :=
  num p k u v*((p-3+1)*(p-3+2))

def d (p k : ℕ) (u : Bool) :=
  den p k u*((p-3+1)*(p-3+2))

def pick (P K k : ℕ) := if P=5 then min 7 (max k 5) else K

theorem d_pos (p k : ℕ) (u : Bool) : 0 < d p k u :=
  Nat.mul_pos (den_pos p k u) (by positivity)

theorem lost_le (T w : ℕ) : lost T w ≤ four T w := by
  unfold lost four
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
    (by omega)) (by omega)

def dominates (P m k : ℕ) (u v : Bool) : Bool :=
  decide (a P m false*d P k u + b P k u v*200*d P m false <
    a P k u*d P m false + b P m false false*200*d P k u ∧
    b P k u v*d P m false < b P m false false*d P k u)

def test (P K k : ℕ) (u v : Bool) : Bool :=
  if K ≤ k ∧ marked P K k u v = true ∧ ¬(u=false ∧ v=false ∧ k=pick P K k)
  then dominates P (pick P K k) k u v else true

end Patterns.Weighted.Champion
