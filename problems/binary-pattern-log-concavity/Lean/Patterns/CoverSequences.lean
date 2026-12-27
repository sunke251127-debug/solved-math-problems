import Patterns.CoverLocation

/-!
# Limits of arbitrary sequences of long winners

A single positive root must exist and must be valid for the
band. Every sufficiently late winner has the target flags and
indices. This conclusion includes ties with shorter words.
-/

noncomputable section
namespace Patterns.Weighted.Cover
open Axis Joint LongPattern Turning CriticalOrder Filter Topology Set

variable {P K J : ℕ} {t : ℝ} {w : ℕ → ℝ} {c : ℕ → Center}

theorem unbounded_of_sequence (hb : ∀ i, 0 ≤ w i ∧ bandBest P K J (c i) (w i))
    (hn : Tendsto (fun i => (c i).n) atTop atTop) : Unbounded P K J := by
  intro N
  obtain ⟨i,hi⟩ := (hn.eventually (eventually_gt_atTop N)).exists
  exact ⟨_,(hb i).1,_,(hb i).2,hi⟩

theorem right_limit (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0)
    (hb : ∀ i, 0 ≤ w i ∧ bandBest P K J (c i) (w i))
    (hn : Tendsto (fun i => (c i).n) atTop atTop) :
    Tendsto w atTop (𝓝[>] t) ∧ ∀ᶠ i in atTop, Target P K (c i) := by
  have he : ∀ a > t, ∀ᶠ i in atTop, w i ∈ Ioo t a ∧ Target P K (c i) := by
    intro a ha
    obtain ⟨N,hN⟩ := locate hp hk hj ht hr ha
    exact (hn.eventually (eventually_gt_atTop N)).mono fun i hi =>
      hN _ (hb i).1 _ (hb i).2 hi
  have hh := he _ (lt_add_one t)
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨?_,?_⟩,
    hh.mono (fun _ h => h.1.1)⟩,hh.mono (fun _ h => h.2)⟩
  · exact fun _ hu => hh.mono (fun _ h => hu.trans h.1.1)
  exact fun a ha => (he a ha).mono (fun _ h => h.1.2)

theorem long_winners (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hb : ∀ i, 0 ≤ w i ∧ bandBest P K J (c i) (w i))
    (hn : Tendsto (fun i => (c i).n) atTop atTop) :
    P < firstOddAtLeast K ∧ ∃ t ∈ LongPattern.window P K J, 0 < t ∧
      firstCoeff P (firstOddAtLeast K) t = 0 ∧
      Tendsto w atTop (𝓝[>] t) ∧ ∀ᶠ i in atTop, Target P K (c i) := by
  have hh := unbounded_of_sequence hb hn
  have ha := hh.above hp hk hj
  obtain ⟨t,⟨ht,hr⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr ha
  exact ⟨ha,t,hh.valid hp hk hj ht hr,ht,hr,right_limit hp hk hj ht hr hb hn⟩

end Patterns.Weighted.Cover
