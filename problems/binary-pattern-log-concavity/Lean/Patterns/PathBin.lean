import Patterns.PathCassini

/-! Reverse minors of the weighted binomial-counting matrix. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

def test (n s i : ℕ) : ℝ := ((n-i).choose s : ℝ)

def entry (n r s : ℕ) : ℝ := w.value r (test n s)

theorem test_nn (n s i : ℕ) : 0 ≤ test n s i := Nat.cast_nonneg _

theorem test_anti (n s : ℕ) : Antitone (test n s) := by
  intro i j hij
  unfold test
  exact_mod_cast Nat.choose_le_choose s (show n-j ≤ n-i by omega)

theorem entry_nn (n r s : ℕ) : 0 ≤ w.entry n r s := w.value_nn _ (test_nn n s)

theorem entry_range (n r s : ℕ) (hs : 1 ≤ s) (he : 0 < w.entry n r s) :
    r+2*s ≤ 2*n := by
  by_contra! h
  have hempty : w.entry n r s = 0 := by
    unfold entry value
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : 2*i < r
    · rw [w.tile_zero _ _ (Or.inr hi), zero_mul]
    · have hj : (n-i).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [test,hj]
  exact he.ne' hempty

theorem test_ordered (n s : ℕ) : Ordered (test n s) := by
  intro i j hij
  by_cases hs : s=0
  · simp [test,hs]
  by_cases h : s ≤ n-(j+1)
  · have hi : n-i = n-(i+1)+1 := by omega
    have hj : n-j = n-(j+1)+1 := by omega
    have hx : (n-i).choose s * (n-i-s) = (n-(i+1)).choose s * (n-i) := by
      rw [hi, Nat.choose_mul_succ_eq]
    have hy : (n-j).choose s * (n-j-s) = (n-(j+1)).choose s * (n-j) := by
      rw [hj, Nat.choose_mul_succ_eq]
    have hratio : (n-j-s)*(n-i) ≤ (n-i-s)*(n-j) := by
      have h₁ : n-i-s=n-j-s+(j-i) := by omega
      have h₂ : n-i=n-j+(j-i) := by omega
      rw [h₁,h₂]
      nlinarith only [Nat.mul_le_mul_right (j-i) (Nat.sub_le (n-j) s)]
    have hm := Nat.mul_le_mul_left ((n-i).choose s * (n-j).choose s) hratio
    have hval : (n-i).choose s * (n-(j+1)).choose s ≤
        (n-(i+1)).choose s * (n-j).choose s := by
      apply Nat.le_of_mul_le_mul_right (c:=(n-i)*(n-j)) _ (Nat.mul_pos (by omega) (by omega))
      nlinarith only [hm, congrArg (fun x => x * (n-j).choose s * (n-j)) hx,
        congrArg (fun y => y * (n-i).choose s * (n-i)) hy]
    unfold test
    exact_mod_cast hval
  · have hz : test n s (j+1) = 0 := by simp [test,Nat.choose_eq_zero_of_lt (not_le.mp h)]
    rw [hz, mul_zero]
    exact mul_nonneg (test_nn _ _ _) (test_nn _ _ _)

theorem entry_minor (n r s : ℕ) :
    w.entry n r s * w.entry n (r+1) (s+1) ≤
      w.entry n r (s+1) * w.entry n (r+1) s := by
  apply w.value_minor
  intro i j hij
  unfold test
  have h : (n-i).choose s * (n-j).choose (s+1) ≤
      (n-i).choose (s+1) * (n-j).choose s := by
    apply Nat.le_of_mul_le_mul_right (c:=s+1) _ (by omega)
    rw [Nat.mul_assoc, Nat.choose_succ_right_eq,
      Nat.mul_comm ((n-i).choose (s+1)) _, Nat.mul_assoc, Nat.choose_succ_right_eq]
    nlinarith only [Nat.mul_le_mul_left ((n-i).choose s * (n-j).choose s)
      (show n-j-s ≤ n-i-s by omega)]
  exact_mod_cast h

end Law
end Patterns.EdgePath
