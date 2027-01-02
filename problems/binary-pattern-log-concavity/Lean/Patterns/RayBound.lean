import Patterns.RayImprove
import Patterns.UniformCount

/-!
# A common word-length bound at the right end of the axis

The pattern cutoff is independent of the weight. Take the maximum
over this finite set of columns, and intersect their final rays.
Every other pattern is already strictly above the reference.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern LastShift Filter Topology Set

variable {P K J : ℕ} {c : Center}

theorem inverse (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) :
    ∃ N, ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → Shortens P K c N (1/t) := by
  by_cases h : Main P K c
  · rcases le_or_gt (firstOddAtLeast K) P with hj|hj
    · exact shorten_of_tail (main_tail h hj)
    exact improve (first_negative h hj) _ _
  exact shorten_of_tail (other_tail hp hk hc h)

theorem eventually_shortens (hp : 1 ≤ P) (hk : 1 ≤ K) (hc : c.fits P K) :
    ∃ N, ∀ᶠ z : ℝ in atTop, Shortens P K c N z := by
  obtain ⟨N,hN⟩ := inverse hp hk hc
  have ht : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine ⟨N,?_⟩
  filter_upwards [ht.eventually hN,eventually_gt_atTop (0:ℝ)] with z h hz
  simpa only [one_div,inv_inv] using h (inv_pos.mpr hz)

theorem eventually_retains (hp : 1 ≤ P) (hk : 1 ≤ K) (J : ℕ) :
    ∃ N, ∀ᶠ z : ℝ in atTop, Retains P K J N z := by
  let B := Uniform.bound P K J
  let s := columns P K J B
  have hf : s.Finite := (column_count P K J B).1
  have he : ∀ c ∈ s, ∃ N, ∀ᶠ z : ℝ in atTop, Shortens P K c N z :=
    fun _ hc => eventually_shortens hp hk hc.1
  choose! f h using he
  obtain ⟨N,hN⟩ := (hf.image f).bddAbove
  have hu : ∀ᶠ z : ℝ in atTop, ∀ c ∈ s, Shortens P K c (f c) z :=
    (eventually_all_finite hf).mpr h
  refine ⟨N,?_⟩
  filter_upwards [hu,eventually_ge_atTop (0:ℝ)] with z hh hz
  intro c hc hi
  rcases lt_or_ge c.p B with hl|hl
  · let d := resize c 1 le_rfl
    have hd : d ∈ s := ⟨hc,hi,hl,rfl⟩
    exact (hh d hd).mono (hN (mem_image_of_mem f hd))
  intro n hn hb hgap
  exact (hgap.not_gt (Uniform.excluded (c:=resize c n (by omega)) hp hk hz hc hi hl hb)).elim

theorem eventually_complete (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    ∃ N, ∀ᶠ z : ℝ in atTop, Complete P K J N z := by
  obtain ⟨N,hN⟩ := eventually_retains hp hk J
  refine ⟨N,?_⟩
  filter_upwards [hN,eventually_ge_atTop (0:ℝ)] with z h hz
  exact LastShift.complete hp hk hj hz h

end Patterns.Weighted.Ray
