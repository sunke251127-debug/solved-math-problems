import Patterns.HermiteThreshold

/-! Sharp three-step log-concavity with and without the boundary correction. -/

noncomputable section
namespace Patterns.Hermite
open Polynomial

def value (edge : Bool) (a : ℝ) (m : ℕ) : ℝ :=
  if edge then (B m).eval a else (E m).eval a

theorem value_step (a : ℝ) (m : ℕ) :
    value true a (m+1) = value false a m + 2*a*value false a (m+1) := by
  simp only [value,if_true,B,deriv_E,eval_add,eval_mul,eval_X,eval_C]
  simp
  ring

theorem value_sum (a : ℝ) (m : ℕ) :
    value false a m = ∑ i ∈ Finset.range (m+1), half (m-i)/(i.factorial : ℝ) * a^i := by
  simp [E,value,eval_finset_sum,eval_monomial]

variable (edge : Bool) {a : ℝ}

theorem det_value (a : ℝ) (m : ℕ) :
    (det edge m).eval a =
      value edge a m ^ 2 - value edge a (m-3) * value edge a (m+3) := by
  cases edge <;> simp [det,adjusted,plain,value,sq]

theorem strict_other (ha : lower edge ≤ a) {m : ℕ} (hm : 3 ≤ m) (h : m ≠ worst edge) :
    value edge a (m-3)*value edge a (m+3) < value edge a m ^ 2 := by
  rw [← sub_pos,← det_value]
  apply lt_of_lt_of_le _ (eval_mono (det_tail edge m hm) (lower_pos edge).le ha)
  cases edge
  · exact plain_except _ hm h
  · exact adjusted_except _ hm h

theorem threshold_test (ha : 0 ≤ a) :
    (0 ≤ (critical edge).eval a) ↔ threshold edge ≤ a := by
  have hh := threshold_spec edge
  have ht := (lower_pos edge).trans hh.1
  constructor
  · intro h
    by_contra! hid
    have := critical_strict edge ha hid
    linarith [hh.2.2]
  · intro h
    have := eval_mono (det_tail edge _ (worst_ge edge)) ht.le h
    change (critical edge).eval _ ≤ (critical edge).eval _ at this
    linarith [hh.2.2]

theorem all_iff (ha : 0 ≤ a) :
    (∀ m : ℕ, 3 ≤ m →
      value edge a (m-3)*value edge a (m+3) ≤ value edge a m ^ 2) ↔ threshold edge ≤ a := by
  rw [← threshold_test edge ha]
  constructor
  · intro hall
    rw [critical,det_value,sub_nonneg]
    exact hall _ (worst_ge edge)
  · intro h m hm
    by_cases he : m = worst edge
    · subst m
      rwa [critical,det_value,sub_nonneg] at h
    · exact (strict_other edge ((threshold_spec edge).1.le.trans
        ((threshold_test edge ha).mp h)) hm he).le

theorem equality_iff (ha : threshold edge ≤ a) {m : ℕ} (hm : 3 ≤ m) :
    value edge a (m-3)*value edge a (m+3) = value edge a m ^ 2 ↔
      m = worst edge ∧ a = threshold edge := by
  have hh := threshold_spec edge
  constructor
  · intro he
    have hi : m = worst edge := by
      by_contra hn
      exact (strict_other edge (hh.1.le.trans ha) hm hn).ne he
    refine ⟨hi, ?_⟩
    subst m
    apply le_antisymm _ ha
    by_contra! hl
    have hd : (critical edge).eval a = 0 := by
      rw [critical, det_value, he, sub_self]
    have := critical_strict edge ((lower_pos edge).trans hh.1).le hl
    linarith [hh.2.2]
  · rintro ⟨rfl,rfl⟩
    have hs := hh.2.2
    rw [critical,det_value,sub_eq_zero] at hs
    exact hs.symm

end Patterns.Hermite
