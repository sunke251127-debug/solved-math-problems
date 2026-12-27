import Patterns.AxisFlowDilationRatio

/-!
# Changing the length in either direction

The derivative of the count ratio and the boundary
term are kept together. The remaining terms depend
affinely on the mean, with opposite roles for the two
nonnegative reserves.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint AxisBand

variable {P K p n i k t : ℕ} {c : Center} {z x y : ℝ}

def backShift (c : Center) (z : ℝ) (i : ℕ) := lengthRatio c (c.n-1) i z

def aheadShift (c : Center) (z : ℝ) (i : ℕ) := lengthRatio c (c.n+1) i z

def backTerm (c : Center) (z : ℝ) (i : ℕ) :=
  c.p*rateChange c (c.n-1) i z + rim c c.n i z/c.row z i

def aheadTerm (c : Center) (z : ℝ) (i : ℕ) :=
  ((c.p:ℝ)-2)*rateChange c (c.n+1) i z - rim c (c.n+1) i z/c.row z i

theorem back_law (hn : 2 ≤ c.n) (hz : 0 < z) (hi : 0 < c.row z i) :
    balanceAt c z i * backShift c z i = spaceAt c z i-1+backTerm c z i := by
  have hh := dilate_counts c (n:=c.n-1) (by omega) i hz.le
  rw [Nat.sub_add_cancel c.hn,show counts c z c.n i=c.row z i from rfl] at hh
  have he := congrArg (fun x : ℝ => ((c.p:ℝ)-2)*x) (marked_mean hz hi)
  have hf := congrArg (fun x : ℝ => (c.p:ℝ)*x) (rateChange_mul c (c.n-1) hi)
  apply mul_right_cancel₀ hi.ne'
  rw [backShift,lengthRatio,mul_assoc,div_mul_cancel₀ _ hi.ne',add_mul,backTerm,add_mul,
    div_mul_cancel₀ _ hi.ne',balanceAt,spaceAt]
  linarith only [hh,he,hf]

theorem ahead_law (hz : 0 < z) (hi : 0 < c.row z i) :
    spaceAt c z i * aheadShift c z i = balanceAt c z i+1+aheadTerm c z i := by
  have hh := dilate_counts c c.hn i hz.le
  rw [show counts c z c.n i=c.row z i from rfl,
    show available c (c.n+1) = available c c.n+1 by
      unfold available
      rw [Nat.cast_succ]
      ring] at hh
  have he := congrArg (fun x : ℝ => (c.p:ℝ)*x) (marked_mean hz hi)
  have hf := congrArg (fun x : ℝ => ((c.p:ℝ)-2)*x) (rateChange_mul c (c.n+1) hi)
  apply mul_right_cancel₀ hi.ne'
  rw [aheadShift,lengthRatio,mul_assoc,div_mul_cancel₀ _ hi.ne',add_mul,aheadTerm,
    sub_mul,div_mul_cancel₀ _ hi.ne',spaceAt,balanceAt]
  linarith only [hh,he,hf]

end Patterns.Weighted.AxisFlow
