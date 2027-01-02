import Patterns.AxisFlowStemFactor

/-!
# Newton order of the translated path factor

The boundary behaves like a single additional vertex.
The order is half the number of vertices, rounded down.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Polynomial

variable {p k r s i j n a b t u d K : ℕ} {e : Bool} {Z z x y : ℝ} {m : Model Z}

namespace Stem

theorem factor_degree (z : ℝ) (e : Bool) (r : ℕ) :
    (factor z e r).natDegree ≤ (r+e.toNat)/2 := by
  have ht : (1+X : ℝ[X]).natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le (by simp) (by simp)
  have ha (a : ℝ) : (C a*(1+X)).natDegree ≤ 1 := by
    exact (natDegree_mul_le).trans (by rw [natDegree_C,zero_add]; exact ht)
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 => simp [factor]
    | 1 =>
      cases e
      · simp [factor]
      rw [factor]
      exact natDegree_add_le_of_degree_le (by simp) (ha _)
    | j+2 =>
      rw [factor]
      apply natDegree_add_le_of_degree_le
      · exact (ih (j+1) (by omega)).trans (by omega)
      exact natDegree_mul_le.trans ((Nat.add_le_add (ha _) (ih j (by omega))).trans (by omega))

theorem factor_good (hz : 0 ≤ z) (e : Bool) (r : ℕ) :
    Four.Good ((r+e.toNat)/2) (factor z e r) :=
  real_good (factor_degree z e r) (factor_pos hz e r) (factor_roots hz e r)

end Stem

end Patterns.Weighted.AxisFlow
