import Patterns.DimerSignRemainder

/-!
# Positive middle value at every admissible frame

The odd case uses the last middle coefficient directly. In
the even case strict positivity of the determinant and
nonnegativity of the two neighbors suffice.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {p : Frame} {b : ℕ} {z : ℝ}

theorem eval_nonneg {f : ℤ → ℝ} (n : ℕ) (hf : ∀ i, 0 ≤ f i) (hz : 0 < z) :
    0 ≤ evaluate n f z :=
  sum_nonneg fun i _ => mul_nonneg (hf i) (pow_nonneg hz.le i)

theorem Frame.all_pos (p : Frame) (hz : 0 < z) : 0 < p.value z := by
  by_cases he : p.r%2=0
  · have hd := Frame.even_det (show p.r=2*(p.r/2) by omega) hz
    have hl : 0 ≤ p.lo z :=
      eval_nonneg (f:=p.left) p.r (fun _ => block_nonneg _ _ _ _ (by positivity)) hz
    have hh : 0 ≤ p.hi z :=
      eval_nonneg (f:=p.right) p.r (fun _ => block_nonneg _ _ _ _ (by positivity)) hz
    have hv : 0 ≤ p.value z := eval_nonneg _ p.mid_nonneg hz
    refine hv.lt_of_ne ?_
    intro h
    rw [Frame.determinant,← h,zero_pow (by decide : 2 ≠ 0),zero_sub] at hd
    exact (neg_nonpos.mpr (mul_nonneg hl hh)).not_gt hd
  exact Frame.value_pos (show p.r=2*(p.r/2)+1 by omega) hz

def Frame.normalized (p : Frame) (z : ℝ) :=
  ((p.k:ℝ)+1) * p.determinant z / (p.value z)^2

theorem Frame.even_gap (hr : p.r=2*b) (hz : 0 < z) : 0 < p.normalized z :=
  div_pos (mul_pos (by positivity) (Frame.even_det hr hz))
    (sq_pos_of_pos (p.all_pos hz))

theorem Frame.normalized_eq (p : Frame) (hz : 0 < z) :
    ((p.k:ℝ)+1)*(1-p.lo z*p.hi z / p.value z^2) = p.normalized z := by
  have hv := p.all_pos hz
  rw [Frame.normalized,Frame.determinant,mul_div_assoc ((p.k:ℝ)+1)]
  rw [sub_div,div_self (sq_pos_of_pos hv).ne']

end Patterns.Weighted.DimerSign
