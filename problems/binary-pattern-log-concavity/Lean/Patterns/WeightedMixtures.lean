import Patterns.ConvBatch
import Patterns.WeightedThreeRows

/-! Independent words may have different extra-hit weights, including zero.
Each word can also have its own positive exponential tilt. -/

noncomputable section
namespace Patterns.Weighted.Family
open Conv

variable (w : Family)

private theorem sum_nonneg (n : ℕ) (f : List Bool → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ sumWords n f := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih =>
    rw [sumWords]
    exact ih _ (fun a => add_nonneg (hf _) (hf _))

theorem words_nn (n k : ℕ) : 0 ≤ w.words n k := by
  cases n with
  | zero => simp [words,count]
  | succ n =>
    rw [words,count]
    apply sum_nonneg
    intro a
    unfold mark
    split
    · exact pow_nonneg w.hz _
    · exact le_rfl

theorem weighted_three_interval (hp : w.a+w.b=1) (n : ℕ) (hn : 1 ≤ n) :
    IntervalRow (w.words n) := by
  intro i j k hij hjk hi hk
  by_cases hj : j=0
  · rwa [show j=i by omega]
  rw [w.weighted_three_support hp n j hn (by omega)]
  rw [w.weighted_three_support hp n k hn (by omega)] at hk
  unfold index at *
  split_ifs at * <;> omega

end Patterns.Weighted.Family

namespace Patterns.Conv

/-- One independently scored word. The weight z is stored in family. -/
structure ScoredWord where
  family : Weighted.Family
  length_three : family.a+family.b=1
  n : ℕ
  hn : 1 ≤ n
  d : ℕ
  u : ℝ
  hu : 0 < u
  useDegree : Bool

namespace ScoredWord

variable (x : ScoredWord)

def shift : ℝ := if x.useDegree then x.family.model.degreeShift else 0
def input : Input := trim x.shift (x.family.words x.n) x.d x.u
def best : ℝ := x.family.best x.useDegree (x.d+1)

theorem controlled {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hb : c ≤ x.best) :
    Controlled c x.input := by
  have hs : 0 ≤ x.shift := by unfold shift; split <;> simp
  apply trim_controlled hs (x.family.words_nn x.n)
    (x.family.weighted_three_interval x.length_three x.n x.hn) hc hc1 x.hu
  intro k hk hu
  have he : gap x.shift (x.family.words x.n) k = x.family.gap x.useDegree x.n k := by
    cases h : x.useDegree <;> simp [gap,Weighted.Family.gap,shift,h]
  rw [he]
  exact hb.trans_lt (x.family.weighted_three_cutoff_bound x.length_three x.useDegree
    (x.d+1) (by omega) x.n k x.hn hk hu)

theorem combine {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {l : List ScoredWord}
    (hl : ∀ x ∈ l, c ≤ x.best) : Controlled c (batch (l.map input)) := by
  apply batch_controlled hc hc1
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact x.controlled hc hc1 (hl x hx)

theorem gap_gt {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {l : List ScoredWord}
    (hl : ∀ x ∈ l, c ≤ x.best) {k : ℕ} (hk : 1 ≤ k)
    (hp : 0 < (batch (l.map input)).values k) :
    c < gap (l.map (fun x => x.shift+(x.d:ℝ))).sum (batch (l.map input)).values k := by
  have h := (combine hc hc1 hl).strict.gap_gt hk hp
  rw [batch_offset, List.map_map] at h
  exact h

end ScoredWord
end Patterns.Conv
