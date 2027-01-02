import Patterns.RatioChoose

/-!
# A binomial expression for the three leading terms

The middle coefficient is bounded below by a telescoping sum.
A nonnegative boundary contribution only reduces the slope. The
word length is encoded by the slack d in the last row.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Finset

variable {d p s : ℕ}

theorem sum_eq (d p s : ℕ) :
    (∑ i ∈ range p, ((d+p+s+1-(i+1)).choose s : ℝ)) =
      bin (d+p) (s+1) - bin d (s+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ']
    have he (i : ℕ) : d+p.succ+s+1-(i+1+1) = d+p+s+1-(i+1) := by omega
    simp only [he,ih]
    unfold bin
    rw [show d+p.succ+s+1-(0+1) = d+p+(s+1) by omega,
      show d+p.succ+(s+1) = d+p+(s+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
    ring

theorem row_left (d p s : ℕ) (hs : 1 ≤ s) :
    ((d+p+s+1).choose (s-1):ℝ) =
      bin (d+p) (s+1) * s * ((s:ℝ)+1) /
        (((d:ℝ)+1+p)*((d:ℝ)+1+p+1)) := by
  let L := d+p+s+1
  have ha := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq L (s-1))
  have hb := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq L s)
  rw [Nat.sub_add_cancel hs,show L-(s-1) = d+p+2 by unfold L; omega] at ha
  rw [show L-s = d+p+1 by unfold L; omega] at hb
  push_cast at ha hb
  rw [bin,← Nat.add_assoc,eq_div_iff (by positivity)]
  change (L.choose (s-1):ℝ)*_ = (L.choose (s+1):ℝ)*_ * _
  linarith only [congrArg (fun a : ℝ => a*((d:ℝ)+p+1)) ha,
    congrArg (fun a : ℝ => a*s) hb]

theorem strict (d : ℕ) (hp : 1 ≤ p) (s : ℕ) :
    bin d (s+1) < bin (d+p) (s+1) := by
  have he := block_gt (show 0 < (d:ℝ)+1 by positivity)
    (show 0 < ((s+1:ℕ):ℝ) by positivity) hp
  rwa [left,lt_div_iff₀ (bin_pos d (s+1)),one_mul] at he

theorem formula_rows (d p t : ℕ) :
    A p t (d+p+1) =
      (4:ℝ)*t*bin d t*bin (d+p) t /
        (((d:ℝ)+1+p)*((d:ℝ)+1+p+1)*(bin (d+p) t-bin d t)^2) := by
  rw [formula,left,identity (bin_pos d t) (bin_pos (d+p) t)]

end Patterns.Weighted.Ratio
