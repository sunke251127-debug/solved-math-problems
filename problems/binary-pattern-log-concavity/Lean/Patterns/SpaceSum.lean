import Patterns.SpaceTerm
import Patterns.JointWords

/-!
# Summing over the number of dimers

This identity holds at every nonnegative weight before taking
any limit. It includes vanishing counts and arbitrary offsets.
The sum can be extended by any number of zero terms.
-/

noncomputable section
namespace Patterns.Weighted.Space
open Finset Axis Joint

variable {Z : ℝ} (w : Model Z) {b : ℕ}

def series (p b s n r a M : ℕ) (z : ℝ) :=
  ∑ i ∈ range (M+1), z^i * term p b s n r i a

theorem initial (p b s n r a M : ℕ) (hr : r ≤ 1) (z : ℝ) :
    series p b s n r a M z = term p b s n r 0 a := by
  rw [series,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),pow_zero,one_mul]
  intro i _ hi
  rw [term_over (by omega : r < 2*i),mul_zero]

theorem series_step (p b s n r a M : ℕ) (z : ℝ) :
    series p b s n (r+2) a (M+1) z =
      (∑ j ∈ range p, series p b s n (r+1) (a+j+1) (M+1) z) +
      z * series p b s n r (a+p) M z := by
  let f (i j : ℕ) := z^i * term p b s n (r+1) i (a+j+1)
  have he : series p b s n (r+2) a (M+1) z =
      (∑ i ∈ range (M+1+1), ∑ j ∈ range p, f i j) +
        z * series p b s n r (a+p) M z := by
    rw [series,sum_range_succ',sum_range_succ' (fun i => ∑ j ∈ range p, f i j)]
    simp only [term_step,term_zero,mul_add,mul_sum,sum_add_distrib,series,f,pow_succ',
      pow_zero,one_mul,mul_assoc]
    ring
  rw [he,sum_comm]
  rfl

theorem expansion (hb : w.boundary = b) (p s n r a M : ℕ) (hM : r/2 ≤ M) :
    series p b s n r a M w.z = row w p s n r a := by
  induction r using Nat.twoStepInduction generalizing a M with
  | zero => rw [initial _ _ _ _ _ _ _ (by omega),term_low,row]
  | one => rw [initial _ _ _ _ _ _ _ (by omega),term_one,row,hb]
  | more r ih ih' =>
    obtain _|M := M
    · omega
    rw [series_step,row,ih (a+p) M (by omega)]
    congr 1
    exact sum_congr rfl fun j _ => ih' (a+j+1) (M+1) (by omega)

theorem literal (c : Center) {z : ℝ} (hz : 0 ≤ z) (k M : ℕ) (hM : (k+rowShift c)/2 ≤ M) :
    series c.p (boundary c) (k+degreeShift c) c.n (k+rowShift c) (offset c) M z =
      c.row z k := by
  let v := c.atWeight z hz
  have hb : v.model.boundary = boundary c := by
    by_cases h : c.base = c.start <;> simp [v,Family.model,Center.atWeight,boundary,h]
  change series _ _ _ _ _ _ _ v.model.z = v.words c.n k
  rw [expansion v.model hb _ _ _ _ _ _ hM,v.words_eq_entry c.n k c.hn]
  rfl

end Patterns.Weighted.Space
