import Patterns.ConvBatch
import Patterns.WeightedThree

/-! Four directions and arbitrary mixtures of all eight length-three pairs. -/

noncomputable section
namespace Patterns.Conv
open Weighted

/-- One of the eight literal pairs at unit extra-hit weight. The exponents
in Weighted.Family are stored after subtracting one. -/
structure Pair where
  family : Family
  length_three : family.a + family.b = 1
  unit : family.z = 1

namespace Pair
variable (p : Pair)

def offset (useDegree : Bool) : ℝ :=
  if useDegree then p.family.model.degreeShift else 0

theorem offset_nn (useDegree : Bool) : 0 ≤ p.offset useDegree := by
  unfold offset
  split <;> simp

theorem support (n k : ℕ) (hn : 1 ≤ n) :
    0 < p.family.words n k ↔ p.family.index k + 2*(k+p.family.model.degreeShift) ≤ 2*n := by
  rw [p.family.three_count p.length_three p.unit n k hn]
  exact_mod_cast Shifted.M_pos n (p.family.index k) (k+p.family.model.degreeShift)

theorem interval (n : ℕ) (hn : 1 ≤ n) : IntervalRow (p.family.words n) := by
  intro i j k _ hj _ hk
  have h := (p.support n k hn).mp hk
  apply (p.support n j hn).mpr
  unfold Family.index at *
  omega

theorem nn (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : 0 ≤ p.family.words n k := by
  rw [p.family.three_count p.length_three p.unit n k hn]
  exact Nat.cast_nonneg _

theorem gap_eq (useDegree : Bool) (n k : ℕ) :
    Conv.gap (p.offset useDegree) (p.family.words n) k = p.family.gap useDegree n k := by
  cases useDegree <;> simp [Conv.gap, Family.gap, offset]

theorem controlled (useDegree : Bool) (n d : ℕ) (hn : 1 ≤ n)
    {u c : ℝ} (hu : 0 < u) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hbest : c ≤ p.family.best useDegree (d+1)) :
    Controlled c (trim (p.offset useDegree) (p.family.words n) d u) := by
  apply trim_controlled (p.offset_nn _) (p.nn n hn) (p.interval n hn) hc hc1 hu
  intro k hk hx
  rw [p.gap_eq]
  exact hbest.trans_lt (p.family.three_cutoff_bound p.length_three p.unit
    useDegree (d+1) (by omega) n k hn hk hx)

end Pair

/-- Allow different lengths, orientations, real tilts, normalizations
and individual lower cutoffs. -/
structure Component where
  pair : Pair
  n : ℕ
  hn : 1 ≤ n
  d : ℕ
  u : ℝ
  hu : 0 < u
  useDegree : Bool

namespace Component

def input (x : Component) : Input :=
  trim (x.pair.offset x.useDegree) (x.pair.family.words x.n) x.d x.u

def best (x : Component) : ℝ := x.pair.family.best x.useDegree (x.d+1)

theorem combine {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {l : List Component}
    (hl : ∀ x ∈ l, c ≤ x.best) :
    Controlled c (batch (l.map input)) := by
  apply batch_controlled hc hc1
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact x.pair.controlled x.useDegree x.n x.d x.hn x.hu hc hc1 (hl x hx)

theorem gap_gt {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {l : List Component}
    (hl : ∀ x ∈ l, c ≤ x.best) {k : ℕ} (hk : 1 ≤ k)
    (hp : 0 < (batch (l.map input)).values k) :
    c < Conv.gap (l.map (fun x => x.pair.offset x.useDegree + (x.d:ℝ))).sum
      (batch (l.map input)).values k := by
  have h := (combine hc hc1 hl).strict.gap_gt hk hp
  rw [batch_offset, List.map_map] at h
  exact h

end Component
end Patterns.Conv
