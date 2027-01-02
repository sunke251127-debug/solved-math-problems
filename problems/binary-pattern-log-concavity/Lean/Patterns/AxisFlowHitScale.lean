import Patterns.AxisFlowHitVariance

/-!
# Scaling the count of extra hits by a nonnegative weight

The predecessor shift introduces one factor
of the activity. Multiplying by that factor
also handles weight zero without cancellation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

theorem hit_prior_weigh (z : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    z*prior (weigh z f) i = z^i*prior f i := by
  cases i with
  | zero => simp [prior]
  | succ i => rw [prior,prior,weigh,pow_succ',mul_assoc]

theorem hit_mark_weigh (z : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    hitMark (weigh z f) i = z^i*hitMark f i := by
  simp only [hitMark,weigh,mul_left_comm (i:ℝ) (z^i)]

theorem HitULC.weighing (h : HitULC r f) (hz : 0 ≤ z) : HitULC r (weigh z f) := by
  intro i j hij
  rcases hz.eq_or_lt with he|hz'
  · subst z
    have ht (a : ℕ) : hitMark (weigh 0 f) a = 0 := by
      cases a <;> simp [hitMark,weigh]
    rw [ht,ht,zero_mul,zero_mul]
  have he : hitRest r (weigh z f) = weigh z (hitRest r f) := by
    ext a
    unfold hitRest weigh
    ring
  rw [he,hit_mark_weigh,hit_mark_weigh]
  apply le_of_mul_le_mul_left _ hz'
  have ha := hit_prior_weigh z (hitRest r f) i
  have hb := hit_prior_weigh z (hitRest r f) j
  linarith only [mul_le_mul_of_nonneg_left (h i j hij) (show 0 ≤ z^i*z^j by positivity),
    congrArg (fun x => z^j*hitMark f j*x) ha,
    congrArg (fun x => z^i*hitMark f i*x) hb]

theorem hit_rest_prior (r : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    prior (hitRest r f) i = ((r:ℝ)+1-i)*prior f i := by
  cases i with
  | zero => simp [prior]
  | succ i => rw [prior,prior,hitRest,Nat.cast_succ]; ring

end Patterns.Weighted.AxisFlow
