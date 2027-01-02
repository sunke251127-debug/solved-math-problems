import Patterns.JointForm
import Patterns.EventualExpansion

/-!
# A single polynomial for all sufficiently long rows

The bound n ≥ a + r p depends on the shift, tiling index and extra
length only. In particular, changing the activity does not change
which positive lengths are represented by the polynomial.
-/

noncomputable section
namespace Patterns.Weighted.Joint
open Polynomial Eventual Finset

def falling (a : ℕ) : ℕ → Form
  | 0 => 1
  | s+1 => falling a s * (1-((a:Form)+(s:Form))*X)

theorem falling_eval {z : ℝ} (a s n : ℕ) (ha : a ≤ n) (hn : 1 ≤ n) :
    atPair z (1/n) (falling a s) = unitScale s n * shifted n s a := by
  induction s with
  | zero => simp [falling,unitScale,shifted,ha]
  | succ s ih =>
    rw [falling, map_mul, ih, map_sub, map_one, map_mul, map_add, map_natCast,
      map_natCast, pair_X, shift_step _ _ _ ha (by positivity), mul_one_div]

def table (p b s : ℕ) : ℕ → ℕ → Form
  | 0, a => falling a s
  | 1, a => (∑ i ∈ range p, falling (a+i+1) s) + b * falling a s
  | j+2, a => (∑ i ∈ range p, table p b s (j+1) (a+i+1)) +
      C X * table p b s j (a+p)

variable {Z : ℝ} (m : Model Z) {p b : ℕ}

theorem table_eval (hb : m.boundary = b) (s r a n : ℕ) (hn : 1 ≤ n)
    (ha : a+r*p ≤ n) :
    atPair m.z (1/n) (table p b s r a) = unitScale s n * row m p s n r a := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 =>
      rw [table,row,falling_eval a s n (by omega) hn]
    | 1 =>
      simp only [one_mul] at ha
      rw [table,row,map_add,map_sum,map_mul,map_natCast,hb,mul_add,Finset.mul_sum,
        falling_eval a s n (by omega) hn, mul_left_comm (b:ℝ)]
      congr 1
      refine sum_congr rfl ?_
      intro i hi
      exact falling_eval _ _ _ (by have := mem_range.mp hi; omega) hn
    | j+2 =>
      simp only [Nat.add_mul, two_mul] at ha
      rw [table,row,map_add,map_sum,map_mul,pair_C,aeval_X,mul_add,Finset.mul_sum,
        ih j (by omega) (a+p) (by omega), mul_left_comm m.z]
      congr 1
      refine sum_congr rfl ?_
      intro i hi
      exact ih (j+1) (by omega) _ (by
        rw [Nat.add_mul, one_mul]
        have := mem_range.mp hi
        omega)

theorem table_limit (hb : m.boundary = b) (hp : m.p = p) (s r a : ℕ) :
    atPair m.z 0 (table p b s r a) = mass m r := by
  have h (a s : ℕ) : atPair m.z 0 (falling a s) = 1 := by
    induction s with
    | zero => rw [falling,map_one]
    | succ s ih =>
      rw [falling,map_mul,ih,map_sub,map_one,map_mul,pair_X,mul_zero,sub_zero,one_mul]
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => rw [table,h,mass]
    | 1 =>
      simp only [table,map_add,map_sum,map_mul,map_natCast,h,sum_const,card_range,
        nsmul_eq_mul,mul_one,mass,hp,hb]
    | j+2 =>
      simp only [table,map_add,map_sum,map_mul,pair_C,aeval_X,
        ih (j+1) (by omega), ih j (by omega), sum_const,card_range,
        nsmul_eq_mul,mass.eq_3,hp]

end Patterns.Weighted.Joint
