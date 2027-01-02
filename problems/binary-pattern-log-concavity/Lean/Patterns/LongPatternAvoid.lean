import Patterns.LongPatternRecursion
import Patterns.LongPatternPair

/-!
# Avoidance estimates before introducing a positive weight

Shifting a starting cost commutes with taking each of the means.
The same relative binomial bound survives all single steps.
-/

noncomputable section
namespace Patterns.Weighted.LongPattern

variable {Z : ℝ} (m : Model Z) {p M n s r a b : ℕ}

theorem norm_nonnegative (he : m.p = p) (hz : m.z = 0) (n s r a : ℕ) :
    0 ≤ norm m p n s r a := by
  induction r generalizing a with
  | zero => rw [zero]; exact shift_nonnegative _ _ _
  | succ r ih =>
    rw [plain m he hz]
    exact step_nonnegative _ (edge_nonnegative m r) ih a

theorem norm_anti (he : m.p = p) (hz : m.z = 0) (n s r : ℕ) :
    Antitone (norm m p n s r) := by
  induction r with
  | zero =>
    rw [show norm m p n s 0 = shifted n s from funext (zero m p n s)]
    exact shift_anti n s
  | succ r ih =>
    rw [show norm m p n s (r+1) = step p (edge m r) (norm m p n s r) from
      funext (plain m he hz n s r)]
    exact step_anti p (edge_nonnegative m r) ih

theorem shift (he : m.p = p) (hz : m.z = 0) (hs : s+1 ≤ M)
    (ha : a+r*p ≤ M*p) (hb : b ≤ a+p) (n : ℕ) :
    ((n:ℝ) - 2*M*p) * norm m p n s r a ≤ n * norm m p n s r b := by
  induction r generalizing a b with
  | zero =>
    rw [zero,zero]
    exact shift_scaled (by simpa using ha) hb hs n
  | succ r ih =>
    rw [plain m he hz,plain m he hz n s r b]
    apply step_le (edge_nonnegative m r)
    rw [Nat.succ_mul] at ha
    exact fun i hi => ih (by omega) (by omega)

theorem two_plain (he : m.p = p) (hz : m.z = 0) (n s r a : ℕ) :
    norm m p n s (r+2) a = step p 0 (step p (edge m r) (norm m p n s r)) a := by
  rw [plain m he hz,show edge m (r+1) = 0 by simp [edge]]
  exact congrArg (fun f => step p 0 f a) (funext (plain m he hz n s r))

theorem pair_three (hp : 5 ≤ p) (he : m.p = p) (hz : m.z = 0)
    (hb : m.boundary ≤ 1) (n s r a : ℕ) :
    norm m p n s r (a+p) ≤ 3 * norm m p n s (r+2) a := by
  rw [two_plain m he hz]
  exact pair_bound hp (edge_nonnegative m r) (edge_upper m hb r)
    (norm_anti m he hz n s r) (norm_nonnegative m he hz n s r) a

theorem compare_pair (hp : 1 ≤ p) (he : m.p = p) (hz : m.z = 0)
    (hs : s+1 ≤ M) (ha : a+(r+2)*p ≤ M*p) (n : ℕ) :
    ((n:ℝ) - 2*M*p) * norm m p n s r (a+p) ≤ n * norm m p n s (r+2) a ∧
    ((n:ℝ) - 2*M*p) * norm m p n s (r+2) a ≤ n * norm m p n s r (a+p) := by
  rw [two_plain m he hz]
  rw [Nat.add_mul,two_mul] at ha
  constructor
  · apply step_lower hp le_rfl
    intro i hi
    apply step_lower hp (edge_nonnegative m r)
    intro j hj
    exact shift m he hz hs (by omega) (by omega) n
  apply step_upper hp le_rfl
  intro i hi
  apply step_upper hp (edge_nonnegative m r)
  intro j hj
  exact shift m he hz hs (by omega) (by omega) n

end Patterns.Weighted.LongPattern
