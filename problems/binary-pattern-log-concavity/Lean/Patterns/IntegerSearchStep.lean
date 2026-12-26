import Patterns.IntegerSearchDegree

/-!
# Exact first differences for supported integer lengths

Only integer denominators are required to be positive. If the
cross product is zero as a polynomial, the tail is constant
and cannot attain a lower bound at or below the reference.
-/

noncomputable section
namespace Patterns.Weighted.IntegerSearch
open Axis Joint LastShift LongPattern Polynomial Filter Topology

variable {P K n m : ℕ} {c : Center} {z y : ℝ}

theorem step_eval (hz : 0 ≤ z) (hn : start c ≤ n) :
    (step c z).eval (n:ℝ) =
      (trial c z (n+1) - trial c z n) *
      ((bot c z).eval ((n+1:ℕ):ℝ) * (bot c z).eval (n:ℝ)) := by
  have hn' := hn.trans (Nat.le_succ n)
  rw [step,cross,eval_sub,eval_mul,eval_comp,eval_add,eval_X,eval_one,eval_mul,eval_comp,
    eval_add,eval_X,eval_one,← Nat.cast_succ,top_eval hz hn',top_eval hz hn,
    bot_eval hz hn',bot_eval hz hn]
  ring

theorem step_zero (hz : 0 ≤ z) (hn : start c ≤ n) :
    (step c z).eval (n:ℝ) = 0 ↔ trial c z (n+1) = trial c z n := by
  rw [step_eval hz hn,mul_eq_zero,or_iff_left (mul_pos
    (bot_pos hz (hn.trans (Nat.le_succ n))) (bot_pos hz hn)).ne',sub_eq_zero]

theorem same_after (hz : 0 ≤ z) (hn : start c ≤ n) (he : step c z = 0)
    (hm : n ≤ m) : trial c z m = trial c z n := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    exact ((step_zero hz (hn.trans hi)).mp (by rw [he,eval_zero])).trans ih

theorem nonzero_at_minimum (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K)
    (hz : 0 ≤ z) (hy : y ≤ reference P K z) (hv : Lower c z y)
    (hn : start c ≤ n) (he : trial c z n = y) : step c z ≠ 0 := by
  intro hh
  obtain ⟨N,hN⟩ := (count_all hp hk hc hz hy hv).1.bddAbove
  let m := max n (N+1)
  have hm : n ≤ m := le_max_left _ _
  have hl : m ≤ N := hN ⟨(start_pos c).trans (hn.trans hm),active hz (hn.trans hm),
    (same_after hz hn hh hm).trans he⟩
  exact (Nat.not_succ_le_self N) ((le_max_right n _).trans hl)

theorem bracket (hz : 0 ≤ z) (hv : Lower c z y) (hn : start c ≤ n)
    (he : trial c z (n+1) = y) :
    (step c z).eval (n:ℝ) ≤ 0 ∧ 0 ≤ (step c z).eval ((n+1:ℕ):ℝ) := by
  have hn' := hn.trans (Nat.le_succ n)
  have hn'' := hn'.trans (Nat.le_succ (n+1))
  rw [step_eval hz hn,step_eval hz hn',he]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (hv _ ((start_pos c).trans hn) (active hz hn)))
    (mul_pos (bot_pos hz hn') (bot_pos hz hn)).le,
    mul_nonneg (sub_nonneg.mpr (hv _ ((start_pos c).trans hn'') (active hz hn'')))
      (mul_pos (bot_pos hz hn'') (bot_pos hz hn')).le⟩

end Patterns.Weighted.IntegerSearch
