import Patterns.RecoveryWays

/-!
# The fixed list of candidates for permanent failure

The arguments u and v are the two orientation bits, in the
order base and start. The minimum-score condition k≥K is imposed
separately. The integer rate is num/den with no binomial sums.
-/

noncomputable section
namespace Patterns.Weighted.Permanent
open Recovery

def marked (P K k : ℕ) (u v : Bool) : Bool :=
  if P=5 then
    if u then decide (5 ≤ k ∧ k ≤ 12)
    else if v then decide (6 ≤ k ∧ k ≤ 12)
    else decide (4 ≤ k ∧ k ≤ 14)
  else if P=6 then
    if v then false else if u then decide (k=4) else decide (4 ≤ k ∧ k ≤ 7)
  else decide (P=7 ∧ u=false ∧ v=false ∧ k=K)

def size (k : ℕ) (u : Bool) := if u then 2*k+1 else 2*k

def left (k : ℕ) (u v : Bool) :=
  if u then
    if v then (k-2)*(2*k-2) else (k-2)*(2*k-3)+(k-1)
  else if v then (k-2)+(k-3)*(2*k-4) else (k-2)*(2*k-3)

def num (p k : ℕ) (u v : Bool) :=
  let b := p-3
  (k+1)*left k u v*b*(b-1)*b.factorial

def den (p k : ℕ) (u : Bool) :=
  let T := size k u
  (T+1)*(T+2)*rising T (p-3)

theorem den_pos (p k : ℕ) (u : Bool) : 0 < den p k u := by
  let T := size k u
  change 0 < (T+1)*(T+2)*rising T (p-3)
  rw [← clear_ways]
  exact Nat.mul_pos (by positivity) (Nat.mul_pos (ways_pos _ _) (Nat.factorial_pos _))

def verify (f : ℕ → Bool → Bool → Bool) : Bool :=
  (List.range 15).all fun k =>
    ((f k true false && f k false true) && f k false false) && f k true true

theorem checked {f : ℕ → Bool → Bool → Bool} (h : verify f = true) {k : ℕ}
    (hk : k < 15) (u v : Bool) : f k u v = true := by
  rw [verify,List.all_eq_true] at h
  have he := h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true] at he
  cases u <;> cases v
  · exact he.1.2
  · exact he.1.1.2
  · exact he.1.1.1
  exact he.2

end Patterns.Weighted.Permanent
