import WordPower
import ClassCount
import Complete5
import Complete7
import SmallResult
import Mathlib.Data.Nat.Choose.Bounds

/-! The count N is specified by the underlying congruence relation.
All numerical inequalities here are exact integer statements. -/
namespace Hex.Honey.Grow

theorem N_initial :
    N 1=1 ∧ N 2=1 ∧ N 3=4 ∧ N 4=8 ∧ N 5=232 ∧ N 7=167 :=
  ⟨catalogue1.number,catalogue2.number,catalogue3.number,catalogue4.number,
    complete5.1.number,complete7.1.number⟩

theorem N_lower (n r : ℕ) (a : 1 ≤ n) (v : r ≤ 3) :
    (9*21^n*(n+r).choose n+1)/2 ≤ N (4*n+3+r) :=
  N_iff.mpr (multiplicity n r a v)

theorem N_upper (k : ℕ) (a : 3 ≤ k) :
    N k * H k ≤ (5*H k+13-20*k).choose (H k-1) := by
  have h := (main_result.2.2 _ a).1
  have c : budget k=5*H k+13-20*k := by
    unfold budget
    rw [if_neg (by omega),min_eq_right (by omega)]
  rw [← c]
  exact N_bound k

theorem N_growth (k : ℕ) (a : 7 ≤ k) :
    21^(k-5) ≤ (N k)^4 ∧ (N k)^4 ≤ 2^(95*k-18) := by
  constructor
  · have t := N_iff.mpr (exponential k a)
    apply le_trans _ (Nat.pow_le_pow_left t 4)
    rw [mul_pow,← pow_mul]
    calc
      _ ≤ 21^(1+((k-3)/4)*4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_right _ (by decide)
  have h := (main_result.2.2 _ (by omega : 3 ≤ k)).1
  have b : N k ≤ N k * H k := by
    simpa using Nat.mul_le_mul_left (N k) (show 1 ≤ H k by omega)
  have q := (b.trans (N_upper k (by omega))).trans (Nat.choose_le_two_pow _ _)
  apply le_trans (Nat.pow_le_pow_left q 4)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Hex.Honey.Grow
