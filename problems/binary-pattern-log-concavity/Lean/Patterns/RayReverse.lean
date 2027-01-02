import Patterns.JointRows

/-!
# Reversing the activity in each row

The first variable is now t = 1/z. Multiplication by t raised to
floor(r/2) keeps every row polynomial at t = 0. Only a single
chosen at an even row index picks up an extra factor of t.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Joint Polynomial Finset

variable {t : ℝ}

def parity (r : ℕ) : Form := if r%2 = 0 then C X else 1

def revTable (p b s : ℕ) : ℕ → ℕ → Form
  | 0, a => falling a s
  | 1, a => (∑ i ∈ range p, falling (a+i+1) s) + b * falling a s
  | r+2, a => parity r * (∑ i ∈ range p, revTable p b s (r+1) (a+i+1)) +
      revTable p b s r (a+p)

theorem parity_eval (t u : ℝ) (r : ℕ) :
    atPair t u (parity r) = if r%2 = 0 then t else 1 := by
  unfold parity
  split <;> simp

theorem single_power (t u : ℝ) (r : ℕ) :
    atPair t u (parity r) * t^((r+1)/2) = t^((r+2)/2) := by
  rw [parity_eval]
  split
  · rw [show (r+2)/2 = (r+1)/2 + 1 by omega,pow_succ,mul_comm]
  rw [one_mul,show (r+1)/2 = (r+2)/2 by omega]

theorem dimer_power (ht : 0 < t) (r : ℕ) :
    t^((r+2)/2) * (1/t) = t^(r/2) := by
  rw [show (r+2)/2 = r/2+1 by omega,pow_succ,mul_assoc,mul_one_div,div_self ht.ne',mul_one]

theorem falling_same (t z u : ℝ) (a s : ℕ) :
    atPair t u (falling a s) = atPair z u (falling a s) := by
  induction s with
  | zero => simp [falling]
  | succ s ih => simp only [falling,map_mul,map_sub,map_one,map_add,map_natCast,pair_X,ih]

theorem rev_eval (ht : 0 < t) (u : ℝ) (p b s r a : ℕ) :
    atPair t u (revTable p b s r a) =
      t^(r/2) * atPair (1/t) u (Joint.table p b s r a) := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => simp [revTable,Joint.table,falling_same t (1/t) u]
  | one =>
    simp only [revTable,Joint.table,map_add,map_sum,map_mul,map_natCast,
      falling_same t (1/t) u,show 1/2 = (0:ℕ) by decide,pow_zero,one_mul]
  | more r ih ih' =>
    rw [revTable,Joint.table,map_add,map_mul,map_sum,ih,map_add,map_sum,map_mul,
      pair_C,aeval_X,mul_add (t^((r+2)/2)),← mul_assoc _ (1/t),dimer_power ht]
    congr 1
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih',← mul_assoc,single_power]

end Patterns.Weighted.Ray
