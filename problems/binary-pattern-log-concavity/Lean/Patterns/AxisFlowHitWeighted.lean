import Patterns.AxisFlowHitMinor

/-!
# Lifting the two coefficient terms to weighted rows

The first term on the right is one degree
lower. Multiplying it by z puts the whole
comparison at degree i+j.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

theorem hit_weigh_minor (z : ℝ) (F G H : ℕ → ℝ) (i j : ℕ) :
    hitMinor (weigh z F) (weigh z G) (weigh z H) i j =
      z^i*z^j*hitMinor F G H i j := by
  unfold hitMinor weigh
  ring

theorem hit_weigh_shift (z : ℝ) (G : ℕ → ℝ) (i j : ℕ) :
    z*hitCross (prior (weigh z G)) (weigh z G) i j = z^i*z^j*hitCross (prior G) G i j := by
  unfold hitCross
  rw [mul_left_comm z,mul_sub,← mul_assoc z,← mul_assoc z,hit_prior_weigh,hit_prior_weigh]
  unfold weigh
  ring

theorem hit_weigh_mark (z : ℝ) (G : ℕ → ℝ) (i j : ℕ) :
    hitCross (hitMark (weigh z G)) (weigh z G) i j = z^i*z^j*hitCross (hitMark G) G i j := by
  rw [hit_mark_cross,hit_mark_cross]
  unfold weigh
  ring

theorem HitPairs.weighted (h : HitPairs k A B F G H) (ha : 0 ≤ A) (hz : 0 ≤ z)
    (hg : Precedes (hitMark G) (prior G)) (i j : ℕ) :
    ((k:ℝ)+1)*hitMinor (weigh z F) (weigh z G) (weigh z H) i j ≤
      A*z*hitCross (prior (weigh z G)) (weigh z G) i j+
        B/((k:ℝ)+1)*hitCross (hitMark (weigh z G)) (weigh z G) i j := by
  rw [hit_weigh_minor,mul_assoc A z,hit_weigh_shift,hit_weigh_mark]
  linarith only [mul_le_mul_of_nonneg_left (h.cross ha hg i j)
    (show 0 ≤ z^i*z^j by positivity)]

end Patterns.Weighted.AxisFlow
