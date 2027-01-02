import Patterns.TurningLiteral
import Patterns.TurningSpacing

/-!
# Two sequences of exact cut points

At v n the length n meets the limiting value. At w n the values at
lengths n and n+1 coincide. A common rectangle gives both comparisons,
including equality, for all n in the tail.
-/

noncomputable section
namespace Patterns.Weighted.Turning
open Joint Axis Low Filter Topology Set

structure OrderAt (x y z r : ℝ) : Prop where
  lt : x < y ↔ r < z
  eq : x = y ↔ z = r
  gt : y < x ↔ z < r

theorem order_of_factor {x y z r u h : ℝ} (hu : 0 < u) (he : x-y = u*h)
    (hs : (h < 0 ↔ r < z) ∧ (h = 0 ↔ z = r) ∧ (0 < h ↔ z < r)) :
    OrderAt x y z r := by
  refine ⟨?_,?_,?_⟩
  · rw [← sub_neg,he,← hs.1]
    simp [mul_neg_iff,hu,hu.not_gt]
  · rw [← sub_eq_zero,he,mul_eq_zero,or_iff_right hu.ne',hs.2.1]
  rw [← sub_pos,he,mul_pos_iff_of_pos_left hu,hs.2.2]

structure Cuts (t d : ℝ) (N : ℕ) (r : ℕ → ℝ) (b : ℝ) : Prop where
  inside : ∀ n ≥ N, r n ∈ Ioo t (t+d)
  anti : ∀ n ≥ N, ∀ m > n, r m < r n
  limit : Tendsto r atTop (𝓝 t)
  displacement : Tendsto (fun n : ℕ => (n:ℝ)*(r n - t)) atTop (𝓝 b)
  spacing : Tendsto (fun n : ℕ => (n:ℝ)^2*(r n - r (n+1))) atTop (𝓝 b)

structure Ladder (P K : ℕ) (c : Center) (t a d : ℝ) (N : ℕ) (v w : ℕ → ℝ) : Prop where
  target : Target P K c
  root_pos : 0 < t
  root : firstCoeff P (firstOddAtLeast K) t = 0
  rate : Rate (quotient c) t a
  pos : 0 < second (quotient c) t
  width : 0 < d
  start : 0 < N
  firstCuts : Cuts t d N v (second (quotient c) t / a)
  nextCuts : Cuts t d N w (2 * second (quotient c) t / a)
  identities : ∀ z ∈ Icc t (t+d), ∀ n ≥ N, Identities c z n
  first : ∀ z ∈ Icc t (t+d), ∀ n ≥ N,
    OrderAt (trial c z n) (reference P K z) z (v n)
  next : ∀ z ∈ Icc t (t+d), ∀ n ≥ N,
    OrderAt (trial c z n) (trial c z (n+1)) z (w n)

variable {P K N : ℕ} {c : Center} {t a b d e : ℝ} {F : Point → ℝ} {r : ℕ → ℝ}

theorem Track.cuts (h : Track t e F r) (hc : Crossing t a b F)
    (hs : ∀ n ≥ N, RootAt t e F n (r n)) (hr : ∀ n ≥ N, r n < t+d) :
    Cuts t d N r (b/a) :=
  ⟨fun n hn => ⟨(hs n hn).inside.1,hr n hn⟩,
    fun n hn m hm => (hs n hn).anti h.patch (hs m (hn.trans hm.le)) hm,
    h.tendsto,h.displacement hc,h.spacing hc⟩

theorem closed_right {p : ℝ → Prop} (h : ∀ᶠ z in 𝓝 t, p z) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ d, 0 < d ∧ d ≤ a ∧ d ≤ b ∧ ∀ z ∈ Icc t (t+d), p z := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min (ε/2) (min a b),by positivity,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro z hz
  apply he
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
  linarith only [hz.2,min_le_left (ε/2) (min a b),hε]

end Patterns.Weighted.Turning
