import Patterns.RayScale

/-!
# Reversing each finite word count at the largest tiling degree

The length can be shorter than any eventual polynomial formula.
Keep all the guarded shifted binomials in the recursion, including
the zero entries outside their support.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Joint Finset

variable {t : ℝ}

def rev (p b s n : ℕ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0, a => shifted n s a
  | 1, a => (∑ i ∈ range p, shifted n s (a+i+1)) + b * shifted n s a
  | r+2, a => (if r%2 = 0 then t else 1) *
      (∑ i ∈ range p, rev p b s n t (r+1) (a+i+1)) + rev p b s n t r (a+p)

theorem rev_eval {Z : ℝ} (w : Model Z) {b : ℕ} (hb : w.boundary = b) (ht : 0 < t)
    (hw : w.z = 1/t) (p s n r a : ℕ) :
    rev p b s n t r a = t^(r/2) * row w p s n r a := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => simp [rev,row]
  | one => simp [rev,row,hb]
  | more r ih ih' =>
    have he := Ray.single_power t 0 r
    rw [Ray.parity_eval] at he
    rw [rev,row,ih,hw,mul_add (t^((r+2)/2)),← mul_assoc _ (1/t),Ray.dimer_power ht]
    congr 1
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih',← mul_assoc,he]

theorem rev_continuous (p b s n r a : ℕ) :
    Continuous (fun t => rev p b s n t r a) := by
  induction r using Nat.twoStepInduction generalizing a with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more r ih ih' =>
    have h : Continuous (fun t : ℝ => if r%2 = 0 then t else 1) := by
      by_cases hr : r%2 = 0
      · simp only [if_pos hr]
        exact continuous_id
      · simp only [if_neg hr]
        exact continuous_const
    exact (h.mul (continuous_finset_sum (range p) fun i _ => ih' (a+i+1))).add (ih (a+p))

theorem even_top (p b s n m a : ℕ) :
    rev p b s n 0 (2*m) a = shifted n s (a+m*p) := by
  induction m generalizing a with
  | zero => simp [rev]
  | succ m ih =>
    rw [Nat.mul_succ,rev,if_pos (by omega),zero_mul,zero_add,ih,Nat.succ_mul]
    congr 1
    omega

theorem odd_top (p b s n m a : ℕ) :
    rev p b s n 0 (2*m+1) a =
      ((m:ℝ)+1) * (∑ i ∈ range p, shifted n s (a+m*p+i+1)) +
        b * shifted n s (a+m*p) := by
  induction m generalizing a with
  | zero => simp [rev]
  | succ m ih =>
    rw [show 2*m.succ+1 = 2*m+1+2 by omega,rev,if_neg (by omega),one_mul,ih,
      show 2*m+1+1 = 2*m.succ by omega,Nat.cast_succ,
      show a+p+m*p = a+m.succ*p by rw [Nat.succ_mul]; omega]
    have he (i : ℕ) : a+i+1+m.succ*p = a+m.succ*p+i+1 := by omega
    simp only [even_top,he]
    ring

end Patterns.Weighted.Ratio
