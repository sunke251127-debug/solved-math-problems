import Patterns.AxisFlowDilation

/-!
# Propagation of the length difference

A double step consumes p letters but contributes two
units to the score. Its contribution carries p minus
two at one offset and p at the next.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {m : Model Z} {p i j s r a b d n k : ℕ} {u v L U x y z : ℝ}

def lengthDiff (p n s r a : ℕ) (z : ℝ) :=
  dilation n s r a (main p n s r a z) (main p n s r (a+1) z)

def markDiff (p n s r a : ℕ) (z : ℝ) :=
  ((p:ℝ)-2)*z*marked p n s r a z - p*z*marked p n s r (a+1) z -
    p*marked p n s (r+1) (a+1) z

def stepDiff (p n s r a : ℕ) (z : ℝ) :=
  z*(((p:ℝ)-2)*main p n s r (a+p) z - p*main p n s r (a+p+1) z) -
    p*main p n s (r+1) (a+p+1) z

private theorem two_main (p n s r a : ℕ) (z : ℝ) :
    main p n s (r+2) a z =
      (∑ j ∈ range p, main p n s (r+1) (a+j+1) z) +
      z*main p n s r (a+p) z := by rw [main]

private theorem two_mark (p n s r a : ℕ) (z : ℝ) :
    marked p n s (r+2) a z =
      (∑ j ∈ range p, marked p n s (r+1) (a+j+1) z) +
      (main p n s r (a+p) z + z*marked p n s r (a+p) z) := by rw [marked]

theorem lengthDiff_step (p n s r a : ℕ) (z : ℝ) :
    lengthDiff p n s (r+2) a z =
      (∑ j ∈ range p, lengthDiff p n s (r+1) (a+j+1) z) +
      z*lengthDiff p n s r (a+p) z + stepDiff p n s r a z := by
  have ht := dilate_walk p n s (r+1) a (fun j => main p n s (r+1) j z)
  have he (u v w y : ℝ) : dilation n s (r+2) a (u+z*w) (v+z*y) =
      dilation n s (r+2) a u v + z*dilation n s r (a+p) w y +
      z*(((p:ℝ)-2)*w-p*y) := by
    unfold dilation
    push_cast
    ring
  unfold lengthDiff
  rw [two_main p n s r a,two_main p n s r (a+1),show a+1+p=a+p+1 by omega,
    he,ht,stepDiff]
  ring

theorem markDiff_step (p n s r a : ℕ) (z : ℝ) :
    markDiff p n s (r+2) a z =
      (∑ j ∈ range p, markDiff p n s (r+1) (a+j+1) z) +
      z*markDiff p n s r (a+p) z + stepDiff p n s r a z := by
  have he (j : ℕ) : a+1+j+1=a+j+1+1 := by omega
  unfold markDiff stepDiff
  rw [two_mark p n s r a,two_mark p n s r (a+1),two_mark p n s (r+1) (a+1)]
  simp only [he,show a+1+p=a+p+1 by omega,sum_sub_distrib,← mul_sum]
  ring

end Patterns.Weighted.AxisFlow
