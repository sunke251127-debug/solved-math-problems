import Patterns.ResZero
import Patterns.AvoidFormula

/-! The complete zero-activity result for arbitrary nested lengths, and the
nonnegative-activity classification when the single extra has length three. -/

noncomputable section
namespace Patterns.Nested.Chain
open Weighted Filter

variable (p : Chain)

theorem zero_strict (base u : Bool) (l K : ℕ) (hK : 1 ≤ K) :
    p.StrictFactorial base u (l+1) 0 K := by
  intro n k hn hk hu
  rw [p.zero_count base u l, p.single_count base u le_rfl zero_le_one] at hu
  rw [p.zero_gap base u l, p.single_gap base u le_rfl zero_le_one]
  exact Family.avoid_degree _ rfl n k hn (hK.trans hk) hu

theorem zero_sInf (base u : Bool) (l : ℕ) (useDegree : Bool) (K : ℕ) (hK : 1 ≤ K) :
    sInf {x : ℝ | ∃ n k, 1 ≤ n ∧ K ≤ k ∧ 0 < p.count base u (l+1) 0 n k ∧
      x = p.gap base u (l+1) 0 useDegree n k} = cutoff base u useDegree K := by
  simp only [p.zero_count base u l, p.zero_gap base u l,
    p.single_count base u le_rfl zero_le_one, p.single_gap base u le_rfl zero_le_one]
  rw [Family.avoid_sInf_formula _ rfl useDegree K hK]
  cases useDegree
  · change ((K:ℝ)+1)/(K+1+shift base u) = ((K:ℝ)+1)/(K+shift base u+1)
    ring
  · simp [cutoff, scale, Family.correction, div_self (show (K:ℝ)+1 ≠ 0 by positivity)]

theorem pair_nonnegative_iff (base u : Bool) (hw : p.width 0 = 1) {z : ℝ} (hz : 0 ≤ z)
    (K : ℕ) (hK : 1 ≤ K) :
    p.StrictFactorial base u 1 z K ↔ z=0 ∨ (base ≠ u ∧ z=2) := by
  rcases hz.eq_or_lt with h|h
  · subst z
    exact iff_of_true (p.zero_strict base u 0 K hK) (.inl rfl)
  · rw [p.pair_iff base u hw h K hK, or_iff_right h.ne']

theorem pair_failure (base u : Bool) (hw : p.width 0 = 1) {z : ℝ} (hz : 0 < z)
    (hb : ¬(base ≠ u ∧ z=2)) (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n in Filter.atTop, ∃ j, (j = K ∨ j = K+1) ∧
      0 < p.count base u 1 z n j ∧ p.gap base u 1 z true n j < 1 := by
  simp only [p.single_count base u hz.le le_rfl, p.single_gap base u hz.le le_rfl]
  refine (p.single base u hz.le le_rfl).adjacent_failure hz ?_ K hK
  have hp : (p.a 0 : ℝ)+p.b 0 = 1 := by exact_mod_cast (show p.a 0+p.b 0=1 from hw)
  simpa only [Family.balanced, single, hp, one_add_one_eq_two] using hb

end Patterns.Nested.Chain
