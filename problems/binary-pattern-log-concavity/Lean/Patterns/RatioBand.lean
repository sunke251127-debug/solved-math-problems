import Patterns.RatioFixed
import Patterns.RayBound
import Patterns.FiniteAxisSupport

/-!
# One final ray for all centers of full degree at bounded scores

The joint limit controls long words within a column. The binomial
inequality then handles the remaining lengths one by one. A weight-
independent pattern cutoff leaves only finitely many columns.
-/

noncomputable section
namespace Patterns.Weighted.Ratio
open Axis Joint LastShift Filter Topology Set

variable {P K J : ℕ} {c : Center} {z : ℝ}

theorem column_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P)
    (hc : c.fits P K) :
    ∀ᶠ z : ℝ in atTop, ∀ n : ℕ, 1 ≤ n → needed c ≤ n → reference P K z < trial c z n := by
  have h : ∀ᶠ x in around 0, 0 < x.1 → reference P K (1/x.1) < trial c (1/x.1) x.2 := by
    by_cases he : Ray.Main P K c
    · exact Ray.main_tail he hj
    exact Ray.other_tail hp hk hc he
  obtain ⟨N,hN⟩ := Joint.rectangle
    (p:=fun t n => 0 < t → reference P K (1/t) < trial c (1/t) n) h
  have hf : ∀ᶠ z : ℝ in atTop, ∀ n ∈ Iio N, 1 ≤ n → needed c ≤ n →
      reference P K z < trial c z n := by
    apply (eventually_all_finite (finite_Iio N)).mpr
    intro n _
    by_cases hn : 1 ≤ n ∧ needed c ≤ n
    · exact (strict_at_top (c:=resize c n hn.1) hp hj hc hn.2).mono fun _ h _ _ => h
    exact Eventually.of_forall fun _ h₁ h₂ => (hn ⟨h₁,h₂⟩).elim
  have ht : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hf,ht.eventually hN,eventually_gt_atTop (0:ℝ)] with z hh hl hz n hn he
  rcases lt_or_ge n N with h|h
  · exact hh n h hn he
  simpa only [one_div_one_div] using hl n h (by positivity)

theorem band_strict (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ P) (J : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ c : Center, c.fits P K → c.k ≤ J → 0 < c.row z c.k →
      needed c ≤ c.n → reference P K z < c.gap z := by
  let B := Uniform.bound P K J
  let S := columns P K J B
  have he : ∀ᶠ z : ℝ in atTop, ∀ c ∈ S, ∀ n : ℕ, 1 ≤ n → needed c ≤ n →
      reference P K z < trial c z n :=
    (eventually_all_finite (column_count P K J B).1).mpr
      fun _ hc => column_strict hp hk hj hc.1
  filter_upwards [he,eventually_ge_atTop (0:ℝ)] with z h hz c hc hi hb hn
  rcases lt_or_ge c.p B with hl|hl
  · exact h (resize c 1 le_rfl) ⟨hc,hi,hl,rfl⟩ c.n c.hn hn
  exact Uniform.excluded hp hk hz hc hi hl hb

theorem small (hp : c.p ≤ 2) (hz : 0 ≤ z) (h : c.gap z ≤ reference P K z) :
    needed c ≤ c.n := by
  have hi := FiniteAxis.upper_row hz h
  have hp' : 1 ≤ c.p := c.hp
  rcases (by omega : c.p = 1 ∨ c.p = 2) with he|he
  · have ht := FiniteAxis.short_support he hz hi
    unfold needed
    rw [he]
    cases hb : c.base <;> cases hs : c.start <;>
      simp [rowShift,degreeShift,offset,boundary,hb,hs] <;> (first | omega | split <;> omega)
  have ht := (c.support_fixed hz (by omega) _).mp hi
  unfold needed
  rw [he]
  cases hb : c.base <;> cases hs : c.start <;>
    simp [rowShift,degreeShift,offset,boundary,hb,hs] at ht ⊢ <;> (first | omega | split <;> omega)

end Patterns.Weighted.Ratio
