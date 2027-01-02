import Patterns.AxisFlowHitOrder

/-!
# The finite-order ultra-log-concavity variance bound

For a row of order r, size bias is dominated in
likelihood-ratio order by shifting the complementary
size bias. The first moment of this comparison
gives the binomial variance bound without division.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

def HitULC (r : ℕ) (f : ℕ → ℝ) : Prop :=
  Precedes (hitMark f) (prior (hitRest r f))

theorem hit_cross_nonpos (h : Precedes f g) (i j : ℕ) : hitCross f g i j ≤ 0 := by
  rcases le_total i j with h'|h'
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h'))
      (sub_nonneg.mpr (h i j h'))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Nat.cast_le.mpr h'))
    (sub_nonpos.mpr (h j i h'))

theorem HitULC.variance (h : HitULC r f) (ht : f N=0) :
    (r:ℝ)*(hitSecond N f*hitTotal N f-hitFirst N f^2) ≤
    hitFirst N f*(r*hitTotal N f-hitFirst N f) := by
  have hn : hitRest r f N = 0 := by rw [hitRest,ht,mul_zero]
  have hh : hitGrid N (hitCross (hitMark f) (prior (hitRest r f))) ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j _ => hit_cross_nonpos h i j
  rw [hit_grid_cross,hit_total_prior hn,hit_first_prior hn,hit_total_rest,hit_first_rest] at hh
  change 2*(hitSecond N f*(r*hitTotal N f-hitFirst N f)-
    hitFirst N f*(r*hitFirst N f-hitSecond N f+(r*hitTotal N f-hitFirst N f))) ≤ 0 at hh
  linarith only [hh]

theorem HitULC.quarter (h : HitULC r f) (hr : 0 < r) (ht : f N=0) :
    2*hitGrid N (hitCross (hitMark f) f) ≤ (r:ℝ)*hitTotal N f^2 := by
  rw [hit_grid_mark]
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by positivity)
  linarith only [h.variance ht,sq_nonneg ((r:ℝ)*hitTotal N f-2*hitFirst N f)]

end Patterns.Weighted.AxisFlow
