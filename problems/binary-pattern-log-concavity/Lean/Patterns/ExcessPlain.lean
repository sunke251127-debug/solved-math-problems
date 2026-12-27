import Patterns.WeightedRows

/-!
# Counting dimers at length three

Expand the one-letter shift kernel by the number of dimers.
The guarded binomial makes the identity valid even outside
the support. The sum deliberately includes impossible terms.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset

variable {r i : ℕ}

def term (z : ℝ) (s n r a i : ℕ) :=
  ((r-i).choose i : ℝ) * z^i * shifted n s (a+(r-i))

def plain (z : ℝ) (s n r a : ℕ) :=
  ∑ i ∈ range (r+1), term z s n r a i

theorem term_zero (z : ℝ) (s n r a : ℕ) :
    term z s n r a 0 = shifted n s (a+r) := by simp [term]

theorem term_out (z : ℝ) (s n a : ℕ) (hi : r < 2*i) :
    term z s n r a i = 0 := by
  rw [term,Nat.choose_eq_zero_of_lt (by omega : r-i < i),Nat.cast_zero,zero_mul,zero_mul]

theorem plain_zero (z : ℝ) (s n a : ℕ) : plain z s n 0 a = shifted n s a := by
  simp [plain,term_zero]

theorem plain_one (z : ℝ) (s n a : ℕ) : plain z s n 1 a = shifted n s (a+1) := by
  rw [plain,sum_range_succ,sum_range_one,term_out z _ _ _ (by decide : 1 < 2*1),add_zero,
    term_zero]

theorem split_term (z : ℝ) (s n a : ℕ) (hi : i ≤ r) :
    term z s n (r+2) a (i+1) =
      term z s n (r+1) (a+1) (i+1) + z * term z s n r (a+1) i := by
  unfold term
  rw [show r+2-(i+1)=r-i+1 by omega,show r+1-(i+1)=r-i by omega,
    show a+(r-i+1)=a+1+(r-i) by omega,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  ring

theorem step (z : ℝ) (s n r a : ℕ) :
    plain z s n (r+2) a =
      plain z s n (r+1) (a+1) + z * plain z s n r (a+1) := by
  have hs : (∑ i ∈ range (r+1), term z s n (r+2) a (i+1)) =
      (∑ i ∈ range (r+1), term z s n (r+1) (a+1) (i+1)) +
      z * plain z s n r (a+1) := by
    rw [plain,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => split_term z s n a (Nat.le_of_lt_succ (mem_range.mp hi))
  have hp : plain z s n (r+1) (a+1) =
      (∑ i ∈ range (r+1), term z s n (r+1) (a+1) (i+1)) + shifted n s (a+1+(r+1)) := by
    rw [plain,sum_range_succ',term_zero]
  rw [plain,sum_range_succ',sum_range_succ,
    term_out z s n a (by omega : r+2 < 2*(r+1+1)),add_zero,hs,term_zero,
    hp,show a+(r+2)=a+1+(r+1) by omega]
  ring

end Patterns.Weighted.Excess
