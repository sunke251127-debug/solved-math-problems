import Patterns.RayScale
import Patterns.AxisFailure

/-!
# The reversed fraction for literal supported words

Both limits at t = 0 are taken only after multiplying by t.
For a positive t the identities are exact, including at
the reciprocal length zero.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint Filter Topology

variable (c : Center) {t u : ℝ}

theorem positive_transfer (ht : 0 < t) (h : 0 < entryAt c t u c.k) :
    0 < atPair (1/t) u (countForm c c.k) := by
  rw [entry_eval c ht] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem trial_at (ht : 0 < t) {n : ℕ} (hn : lengthBound c ≤ n)
    (h : 0 < entryAt c t (1/n) c.k) :
    0 < counts c (1/t) n c.k ∧ (compactGap c).val t (1/n) = t*trial c (1/t) n := by
  have hi := positive_transfer c ht h
  have hz : 0 ≤ 1/t := by positivity
  have hb := count_support c hz hn hi
  rw [rescaled c ht hi.ne',quotient_eval c hz n hn hb]
  exact ⟨hb,rfl⟩

theorem entry_joint (i : ℕ) :
    Tendsto (fun x : ℝ × ℕ => entryAt c x.1 (1/x.2) i) (around 0)
      (𝓝 (entryAt c 0 0 i)) := by
  have joint (p : Form) (z : ℝ) :
      Tendsto (fun x : ℝ × ℕ => atPair x.1 (1/x.2) p) (around z)
        (𝓝 (atPair z 0 p)) := by
    have ht := ((continuous_pair p).tendsto (z,0)).comp (tendsto_pair z)
    simp only [Function.comp_def] at ht
    exact ht
  exact joint (entryForm c i) 0

theorem supported :
    ∀ᶠ x in around 0, 0 < x.1 →
      0 < counts c (1/x.1) x.2 c.k ∧
        (compactGap c).val x.1 (1/x.2) = x.1*trial c (1/x.1) x.2 := by
  filter_upwards [(entry_joint c c.k).eventually_const_lt (entry_positive c c.k),
    tendsto_snd.eventually (eventually_ge_atTop (lengthBound c))] with x hh hn ht
  exact trial_at c ht hn hh

theorem column_at (ht : 0 < t) :
    let w := c.atWeight (1/t) (by positivity)
    (compactGap c).val t 0 = t * column w.model (w.correction false) c.k := by
  have hz : 0 ≤ 1/t := by positivity
  rw [rescaled c ht (count_pos c hz _).ne',quotient_limit c hz]

theorem odd_at (hb : c.base = true) (hs : c.start = true) (ho : c.k%2 = 1)
    (ht : 0 < t) :
    (compactGap c).val t 0 = t * Low.oddGap c.k ((1/t)/(c.p:ℝ)^2) := by
  let w := c.atWeight (1/t) (by positivity)
  exact (column_at c ht).trans
    (congrArg (fun x : ℝ => t*x) (limit_eq w hb hs (P:=c.p) rfl rfl ho))

end Patterns.Weighted.Ray
