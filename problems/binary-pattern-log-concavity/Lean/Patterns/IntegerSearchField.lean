import Patterns.IntegerSearchAll
import Patterns.ContactCount
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The infimum belongs to the field of the weight

Each possible value has a rational expression with a positive
denominator. The degree in the weight depends on the score bound,
even when the length of a minimizing word is very large.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Joint Axis LongPattern Polynomial Set Low

def Presented (M : ℕ) (z y : ℝ) :=
  ∃ f : Law, f.num.natDegree ≤ M ∧ f.den.natDegree ≤ M ∧
    0 < aeval z f.den ∧ f.value z = y

variable {P K J M : ℕ} {z y U : ℝ}

theorem present (hz : 0 ≤ z) (hy : y ∈ tested P K J U z) :
    Presented (max (firstOddAtLeast K) (J+1)) z y := by
  rcases hy with rfl|⟨c,⟨hc,hi⟩,rfl⟩
  · rcases min_choice (scale 1 K) (oddGap (firstOddAtLeast K) (z/(P:ℝ)^2)) with h|h
    · obtain ⟨ha,hb⟩ := flat_degree K
      exact ⟨flatLaw K,ha.trans (Nat.zero_le _),hb.trans (Nat.zero_le _),
        flat_den K z,(flat_value K z).trans h.symm⟩
    obtain ⟨ha,hb⟩ := odd_degree P (firstOddAtLeast K)
    exact ⟨_,ha.trans (le_max_left _ _),hb.trans (le_max_left _ _),
      odd_den _ _ hz,(odd_value _ _ hz).trans h.symm⟩
  have hl : c.k+rowShift c ≤ J+1 :=
    Nat.add_le_add (in_scope hc).2.1 (by unfold rowShift; split <;> omega)
  obtain ⟨ha,hb⟩ := center_degree c
  exact ⟨_,ha.trans (hl.trans (le_max_right _ _)),hb.trans (hl.trans (le_max_right _ _)),
    center_den c hi,center_value c hi⟩

theorem band_field (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) : ∃ y, IsGLB (scores P K J z) y ∧ Presented (J+1) z y := by
  obtain ⟨y,hy,hl,_⟩ := all_weights hp hk hj hz le_rfl
  exact ⟨y,hl,by simpa [max_eq_right (hj.trans (Nat.le_succ J))] using present hz hy.1⟩

theorem full_field (hz : 0 ≤ z) (hs : Solves P K J U z) :
    ∃ y, IsGLB (values P K z) y ∧ Presented (max (firstOddAtLeast K) (J+1)) z y := by
  obtain ⟨y,hy,hg,_⟩ := hs
  exact ⟨y,hg,present hz hy.1⟩

theorem Presented.rational (h : Presented M z y) {q : ℚ} (hz : z = (q:ℝ)) :
    ∃ r : ℚ, y = (r:ℝ) := by
  obtain ⟨f,_,_,_,rfl⟩ := h
  refine ⟨f.num.eval q / f.den.eval q,?_⟩
  rw [hz,Law.value]
  change aeval (algebraMap ℚ ℝ q) f.num / aeval (algebraMap ℚ ℝ q) f.den =
    algebraMap ℚ ℝ _
  rw [aeval_algebraMap_apply_eq_algebraMap_eval,aeval_algebraMap_apply_eq_algebraMap_eval,
    map_div₀]

theorem eval_integral (hz : IsIntegral ℚ z) (p : ℚ[X]) : IsIntegral ℚ (aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n r =>
    rw [aeval_monomial]
    exact isIntegral_algebraMap.mul (hz.pow n)

theorem Presented.algebraic (h : Presented M z y) (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ y := by
  obtain ⟨f,_,_,_,rfl⟩ := h
  have ht := isAlgebraic_iff_isIntegral.mp hz
  rw [Law.value,div_eq_mul_inv]
  exact isAlgebraic_iff_isIntegral.mpr ((eval_integral ht _).mul (eval_integral ht _).inv)

theorem band_rational (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    {q : ℚ} (hq : 0 ≤ q) : ∃ r : ℚ, IsGLB (scores P K J q) (r:ℝ) := by
  obtain ⟨y,hy,he⟩ := band_field hp hk hj (show 0 ≤ (q:ℝ) by exact_mod_cast hq)
  obtain ⟨r,rfl⟩ := he.rational (q:=q) rfl
  exact ⟨r,hy⟩

theorem band_algebraic (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (ha : IsAlgebraic ℚ z) :
    ∃ y, IsGLB (scores P K J z) y ∧ IsAlgebraic ℚ y := by
  obtain ⟨y,hy,he⟩ := band_field hp hk hj hz
  exact ⟨y,hy,he.algebraic ha⟩

end Patterns.Weighted.IntegerSearch
