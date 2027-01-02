import Patterns.FiniteAxisPoly
import Patterns.FiniteAxisDifference

/-!
# Compute the coefficient lists of literal word counts

Use the weighted binomial recursion, with a guard below its support.
Every two recursive steps consume at least one unit of length.
For p ≥ 2 each step needs a unit, up to the boundary correction.
The proof covers arbitrary positive p, including the three-bit case.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly
open Axis

def bin (n s a : ℕ) : Coeff :=
  if a+s ≤ n then [Int.ofNat ((n-a).descFactorial s / s.factorial)] else []

def table (e p n : ℕ) : ℕ → ℕ → ℕ → Coeff
  | 0, s, a => bin n s a
  | 1, s, a => add (add (bin n (s+1) a) (times (-1) (bin n (s+1) (a+p))))
      (times e (bin n s a))
  | j+2, s, a =>
      if (if p = 1 then a+s+(j+2)/2 ≤ n else a+s+(j+2) ≤ n+e) then
        add (add (table e p n (j+1) (s+1) a) (times (-1) (table e p n (j+1) (s+1) (a+p))))
          (0 :: table e p n j s (a+p))
      else []

def counts (b u : Bool) (p n k : ℕ) : Coeff :=
  let e := if b = u then 0 else 1
  table e p n (k + if b && !u then 1 else 0) (k + if b && u then 1 else 0) e

variable {Z : ℝ} (m : Model Z) {p e : ℕ}

theorem value_bin (z : ℝ) (n s a : ℕ) :
    value z (bin n s a) = shifted n s a := by
  unfold bin shifted
  rw [← Nat.choose_eq_descFactorial_div_factorial]
  split_ifs <;> first | omega | simp [value,Nat.choose_eq_zero_of_lt (show n-a < s by omega)] |
    simp [value]

theorem value_table (hp : 1 ≤ p) (hb : m.boundary = e) (s n r a : ℕ) :
    value m.z (table e p n r s a) = row m p s n r a := by
  induction r using Nat.strong_induction_on generalizing s a with
  | h r ih =>
    match r with
    | 0 => rw [table,row,value_bin]
    | 1 =>
      rw [one m hp,table,value_add,value_add,value_times,value_times,
        value_bin,value_bin,value_bin,hb]
      push_cast
      ring
    | j+2 =>
      rw [table]
      by_cases ht : (if p = 1 then a+s+(j+2)/2 ≤ n else a+s+(j+2) ≤ n+e)
      · rw [if_pos ht,step m hp,value_add,value_add,value_times,value,
          ih (j+1) (by omega),ih (j+1) (by omega),ih j (by omega)]
        push_cast
        ring
      rw [if_neg ht,value]
      split at ht
      · rw [row_empty m hp _ _ _ _ (by omega)]
      rw [below m (show 2 ≤ p by omega) hb _ _ _ _ (by omega)]

theorem value_counts (c : Center) {z : ℝ} (hz : 0 ≤ z) (k : ℕ) :
    value z (counts c.base c.start c.p c.n k) = c.row z k := by
  let w := c.atWeight z hz
  have hb : w.model.boundary = (↑w.offset : ℝ) := by
    simp only [Family.model,Family.offset]
    split <;> simp
  change _ = w.words c.n k
  rw [Family.words_eq_entry _ _ _ c.hn,entry]
  exact value_table w.model (p:=c.p) c.hp hb _ _ _ _

end Patterns.Weighted.FiniteAxis.IntPoly
