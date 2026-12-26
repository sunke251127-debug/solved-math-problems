import Patterns.LastShiftNumber
import Patterns.TurningLiteral

/-!
# The first nonzero correction at a passing critical weight

At fixed weight the level numerator has bounded degree. When the
first correction vanishes, passing to the next fraction removes
one factor of X. Only the original level needs a nonvanishing proof.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern LastShift Polynomial Filter Topology

/-- The first nonzero correction is the coefficient of u^(e+1). -/
def Leading (t b : ℝ) : ℕ → Fraction → Prop
  | 0, f => first f t = b ∧ b ≠ 0
  | e+1, f => first f t = 0 ∧ Leading t b e f.step

def numerator (f : Fraction) (t : ℝ) :=
  specialize t f.top - C (f.val t 0) * specialize t f.bot

variable {f : Fraction} {t b : ℝ} {e m : ℕ}

theorem step_polynomial (hd : atPair t 0 f.bot ≠ 0) :
    X * specialize t f.step.top = C (atPair t 0 f.bot) * numerator f t := by
  apply Polynomial.funext
  intro u
  rw [numerator,eval_mul,eval_X,specialize_eval,eval_mul,eval_C,eval_sub,specialize_eval,
    eval_mul,eval_C,specialize_eval,Fraction.val,Fraction.step]
  simp only [map_sub,map_mul,pair_C,pair_zero] at hd ⊢
  rw [Joint.split f.top t u,Joint.split f.bot t u]
  field_simp
  ring

theorem degree_drop (hd : atPair t 0 f.bot ≠ 0) (hx : numerator f t ≠ 0)
    (hz : first f t = 0) :
    numerator f.step t ≠ 0 ∧
      (numerator f.step t).natDegree + 1 = (numerator f t).natDegree := by
  have he := step_polynomial hd
  have hs : numerator f.step t = specialize t f.step.top := by
    change f.step.val t 0 = 0 at hz
    rw [numerator,hz,map_zero,zero_mul,sub_zero]
  rw [← hs] at he
  have hn : numerator f.step t ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact (mul_ne_zero (C_ne_zero.mpr hd) hx) he.symm
  have hi := congrArg natDegree he
  rw [natDegree_mul X_ne_zero hn,natDegree_X,natDegree_C_mul hd,add_comm] at hi
  exact ⟨hn,hi⟩

theorem leading_of_degree (hd : atPair t 0 f.bot ≠ 0) (hx : numerator f t ≠ 0)
    (hm : (numerator f t).natDegree ≤ m) :
    ∃ e b, Leading t b e f ∧ e + 1 ≤ m := by
  induction m generalizing f with
  | zero =>
    have he := step_polynomial hd
    have hn : specialize t f.step.top ≠ 0 := by
      intro h
      rw [h,mul_zero] at he
      exact (mul_ne_zero (C_ne_zero.mpr hd) hx) he.symm
    have hi := congrArg natDegree he
    rw [natDegree_mul X_ne_zero hn,natDegree_X,natDegree_C_mul hd] at hi
    omega
  | succ m ih =>
    by_cases hz : first f t = 0
    · obtain ⟨hn,hs⟩ := degree_drop hd hx hz
      obtain ⟨e,b,hb,he⟩ := ih (f.step_nonzero hd) hn (by omega)
      exact ⟨e+1,b,⟨hz,hb⟩,by omega⟩
    exact ⟨0,first f t,⟨rfl,hz⟩,by omega⟩

theorem Leading.ne (h : Leading t b e f) : b ≠ 0 := by
  induction e generalizing f with
  | zero => exact h.2
  | succ e ih => exact ih (f:=f.step) h.2

theorem Leading.pos_order (h : Leading t b e f) (hz : first f t = 0) : 0 < e := by
  cases e with
  | zero => exact False.elim (h.ne (h.1.symm.trans hz))
  | succ => exact Nat.succ_pos _

theorem Leading.order_one (h : Leading t b e f) (hz : first f t = 0) :
    e = 1 ↔ second f t ≠ 0 := by
  cases e with
  | zero => exact False.elim ((h.pos_order hz).ne rfl)
  | succ e =>
    cases e with
    | zero =>
      have hs : second f t = b := h.2.1
      simp [hs,h.ne]
    | succ e =>
      have hs : second f t = 0 := h.2.1
      simp [hs]

theorem leading {P K : ℕ} (hp : 1 ≤ P) (hk : 1 ≤ K) {c : Center} (hc : Target P K c)
    (ht : 0 < t) (he : firstCoeff P (firstOddAtLeast K) t = 0)
    (hv : LocalAxis.ColumnPass P K c t) :
    ∃ e b, Leading t b e (quotient c) ∧ 0 < e ∧ e+1 ≤ 2*(c.k+1) := by
  have hx : numerator (quotient c) t ≠ 0 := by
    unfold numerator
    rw [hc.right ht he le_rfl]
    exact lower_nonconstant hp hk hc.fits ht le_rfl hv
  obtain ⟨e,b,hb,hn⟩ := leading_of_degree (quotient_origin c ht.le) hx
    (level_degree c t ((quotient c).val t 0))
  obtain ⟨a,ha⟩ := hc.rate ht he
  simpa [degreeShift,hc.base,hc.start] using
    show ∃ e b, Leading t b e (quotient c) ∧ 0 < e ∧ e+1 ≤ 2*(c.k+degreeShift c) from
      ⟨e,b,hb,hb.pos_order ha.zero,hn⟩

end Patterns.Weighted.CriticalOrder
