import Patterns.AxisFlowDoubleExtra

/-!
# The four boundary orientations at width two

A starting offset of one puts the shorter row at
the same excess as the unshifted count. In that
case the longer row can be added as a small correction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Space Switch Finset

variable {s r j i a n k m d : ℕ} {c : Center} {x y z t e u v w X Y A B C D E L R : ℝ}

def doubleFits (v X : ℝ) : Prop := (1-1/4000000)*X ≤ v ∧ (1-1/4000000)*v ≤ X

theorem double_add (hX : 0 ≤ X)
    (hv : (1-1/5000000)*X ≤ v ∧ v ≤ (1+1/1000000000)*X)
    (hw : 0 ≤ w) (hu : w ≤ (1/100000000)*X) : doubleFits (w+v) X := by
  constructor <;> linarith only [hX,hv.1,hv.2,hw,hu]

theorem DoubleRoot.mixed (h : DoubleRoot z t e) (hk : 1000000000000000000 ≤ k)
    (hs : k-1 ≤ s) (hs' : s ≤ k+2) (hr : k-1 ≤ r) (hr' : r ≤ k+2) (hj : j ≤ 100004)
    (hn : n=s+r+j) (ha : a ≤ 1) :
    doubleFits (mix main a 2 n s r a z) (doubleTarget t e k (r-a) j) := by
  have hl : k-3 ≤ s := by omega
  have hu : s ≤ k+3 := by omega
  have h₀ : k-3 ≤ r := by omega
  have h₁ : r ≤ k+3 := by omega
  interval_cases a
  · have hh := h.estimate hk hl hu h₀ h₁ hj (by omega : n=s+r+j+0)
    have hv := h.target k r j
    simp only [mix,front,Nat.cast_zero,zero_mul,ite_self,add_zero,Nat.sub_zero]
    simpa only [zero_add] using double_add (w:=0) hv hh le_rfl (by positivity)
  obtain _|r := r
  · omega
  rw [mix_succ,Nat.cast_one,one_mul,Nat.add_sub_cancel]
  have hh := h.estimate hk hl hu (by omega : k-3 ≤ r) (by omega : r ≤ k+3) hj
    (by omega : n=s+r+j+1)
  apply double_add (h.target _ _ _) hh (main_nn _ _ _ _ _ h.nonneg)
  cases j with
  | zero =>
    rw [double_empty h.nonneg (by omega)]
    exact mul_nonneg (by norm_num) (h.target _ _ _)
  | succ j =>
    have hm := (h.estimate hk hl hu h₀ h₁ (by omega : j ≤ 100004)
      (by omega : n=s+(r+1)+j+1)).2
    linarith only [hm,h.extra hk hj r,h.target k r (j+1)]

end Patterns.Weighted.AxisFlow
