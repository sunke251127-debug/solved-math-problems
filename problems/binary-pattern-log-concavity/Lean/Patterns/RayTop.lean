import Patterns.RayReverse

/-!
# The leading activity terms at every inverse length

At the largest possible dimer count, an even row has no ordinary
steps. An odd row has one such step in any of l+1 positions, or
one distinguished boundary term.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Joint Polynomial Finset

theorem even_value (u : ℝ) (p b s l a : ℕ) :
    atPair 0 u (revTable p b s (2*l) a) = atPair 0 u (falling (a+l*p) s) := by
  induction l generalizing a with
  | zero => simp [revTable]
  | succ l ih =>
    rw [Nat.mul_succ,revTable,map_add,map_mul,parity_eval,if_pos (by omega),
      zero_mul,zero_add,ih,show a+p+l*p = a+l.succ*p by rw [Nat.succ_mul]; omega]

theorem odd_value (u : ℝ) (p b s l a : ℕ) :
    atPair 0 u (revTable p b s (2*l+1) a) =
      ((l:ℝ)+1) * (∑ i ∈ range p, atPair 0 u (falling (a+l*p+i+1) s)) +
        b * atPair 0 u (falling (a+l*p) s) := by
  induction l generalizing a with
  | zero => simp [revTable]
  | succ l ih =>
    rw [show 2*l.succ+1 = 2*l+1+2 by omega,revTable,map_add,map_mul,parity_eval,
      if_neg (by omega),one_mul,map_sum,ih,
      show 2*l+1+1 = 2*l.succ by omega,Nat.cast_succ,
      show a+p+l*p = a+l.succ*p by rw [Nat.succ_mul]; omega]
    have he (i : ℕ) : a+i+1+l.succ*p = a+l.succ*p+i+1 := by omega
    simp only [even_value,he]
    ring

theorem falling_origin (a s : ℕ) : atPair 0 0 (falling a s) = 1 := by
  induction s with
  | zero => rw [falling,map_one]
  | succ s ih =>
    rw [falling,map_mul,ih,map_sub,map_one,map_mul,pair_X,mul_zero,sub_zero,one_mul]

def lead (p b r : ℕ) : ℝ :=
  if r%2 = 0 then 1 else (((r/2:ℕ):ℝ)+1)*p+b

theorem origin (p b s r a : ℕ) : atPair 0 0 (revTable p b s r a) = lead p b r := by
  unfold lead
  split
  next h =>
    rw [show r = 2*(r/2) by omega,even_value,falling_origin]
  next h =>
    have hl := odd_value 0 p b s (r/2) a
    rw [show 2*(r/2)+1 = r by omega] at hl
    simp only [hl,falling_origin,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem lead_pos {p : ℕ} (hp : 1 ≤ p) (b r : ℕ) : 0 < lead p b r := by
  have h : 0 < p := hp
  unfold lead
  split <;> positivity

end Patterns.Weighted.Ray
