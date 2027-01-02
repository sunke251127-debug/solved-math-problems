import Patterns.JointRows

/-!
# One step before the row polynomial becomes exact

At a + r p = n + 1 only the term taking r successive shifts of
size p is out of range. Its continued binomial coefficient is
choose(-1,s) = (-1)^s. This is independent of the weight.
-/

noncomputable section
namespace Patterns.Weighted.LastShift
open Joint Eventual Finset Polynomial

variable {z : ℝ} {n s a r p b : ℕ}

theorem overrun (z : ℝ) (s : ℕ) (hn : 1 ≤ n) :
    atPair z (1/n) (falling (n+1) s) = unitScale s n * (-1)^s := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  induction s with
  | zero => simp [falling,unitScale]
  | succ s ih =>
    rw [falling,map_mul,ih,map_sub,map_one,map_mul,map_add,map_natCast,map_natCast,
      pair_X,unitScale,unitScale,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      Nat.cast_succ,pow_succ,pow_succ]
    field_simp
    ring

theorem overrun_shift (z : ℝ) (s : ℕ) (hn : 1 ≤ n) (he : a = n+1) :
    atPair z (1/n) (falling a s) =
      unitScale s n * (shifted n s a + (-1)^s) := by
  subst a
  rw [overrun z s hn, shifted,if_neg (by omega),zero_add]

private theorem last_sum (x y : ℕ → ℝ) (q d : ℝ) (hp : 1 ≤ p)
    (h : ∀ i, i+1 < p → x i = q * y i)
    (hl : ∀ i, i+1 = p → x i = q * (y i + d)) :
    (∑ i ∈ range p, x i) = q * ((∑ i ∈ range p, y i) + d) := by
  obtain ⟨j,rfl⟩ : ∃ j, p = j+1 := ⟨p-1,by omega⟩
  rw [sum_range_succ,sum_range_succ,hl j rfl,add_assoc,mul_add q (∑ i ∈ range j, y i),
    mul_sum]
  exact congrArg (· + q * (y j + d)) (sum_congr rfl fun i hi =>
    h i (by have := mem_range.mp hi; omega))

theorem table_step {Z : ℝ} (m : Model Z) (hb : m.boundary = b)
    (hp : 1 ≤ p) (s : ℕ) (hn : 1 ≤ n) (he : a+r*p = n+1) :
    atPair m.z (1/n) (table p b s r a) =
      unitScale s n * (row m p s n r a + (-1)^s) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 =>
      rw [table,row]
      exact overrun_shift _ _ hn (by simpa using he)
    | 1 =>
      rw [one_mul] at he
      rw [table,row,map_add,map_sum,map_mul,map_natCast,hb,falling_eval _ _ _ (by omega) hn,
        add_right_comm (∑ i ∈ range p, shifted n s (a+i+1)),mul_add,
        mul_left_comm (b:ℝ)]
      refine congrArg (· + _) (last_sum _ _ _ _ hp ?_ ?_)
      · exact fun i hi => falling_eval _ _ _ (by omega) hn
      · exact fun i hi => overrun_shift _ _ hn (by omega)
    | j+2 =>
      rw [Nat.add_mul,two_mul] at he
      rw [table,row,map_add,map_sum,map_mul,pair_C,aeval_X,
        table_eval m hb s j (a+p) n hn (by omega),
        add_right_comm (∑ i ∈ range p, row m p s n (j+1) (a+i+1)),mul_add,mul_left_comm m.z]
      refine congrArg (· + _) (last_sum _ _ _ _ hp ?_ ?_)
      · exact fun i hi => table_eval m hb _ _ _ _ hn (by rw [Nat.succ_mul]; omega)
      · exact fun i hi => ih (j+1) (by omega) (by rw [Nat.succ_mul]; omega)

end Patterns.Weighted.LastShift
