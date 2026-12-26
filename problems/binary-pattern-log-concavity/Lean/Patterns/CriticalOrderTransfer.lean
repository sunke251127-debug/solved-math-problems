import Patterns.CriticalOrderLocation

/-!
# Local transfer to the unrestricted family

A cover need only improve strict failures. On every side where such
a cover exists, one fixed score band has the same lower bounds, even
when the infimum is the reference and no finite center attains it.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

def CoverOn (P K : ℕ) (l : Filter ℝ) :=
  ∃ s : Set Center, s.Finite ∧ (∀ d ∈ s, d.fits P K) ∧ ∀ᶠ z in l, covers P K s z

variable {P K J : ℕ} {t z : ℝ} {l : Filter ℝ} {s : Set Center}

theorem lower_bounds (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (hz : 0 ≤ z) (hf : ∀ c ∈ s, c.fits P K) (hi : ∀ c ∈ s, c.k ≤ J)
    (hc : covers P K s z) :
    lowerBounds (values P K z) = lowerBounds (scores P K J z) := by
  ext b
  constructor
  · rintro h _ ⟨c,hm,_,hs,rfl⟩
    exact h ⟨c,hm,hs,rfl⟩
  intro h
  have hb : b ≤ reference P K z := by
    by_contra! hh
    obtain ⟨x,hx,hg⟩ := sharp hp hk hj hz hh
    exact hg.not_ge (h hx)
  rintro _ ⟨d,hd,hs,rfl⟩
  by_contra! hl
  obtain ⟨c,hm,n,hn,hw,hg⟩ := hc d ⟨hd,hs,hl.trans_le hb⟩
  exact hl.not_ge ((h ⟨resize c n hn,hf c hm,hi c hm,hw,rfl⟩).trans hg)

theorem CoverOn.restrict (h : CoverOn P K l) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : ∀ᶠ z in l, 0 ≤ z) :
    ∃ J ≥ firstOddAtLeast K, ∀ᶠ z in l, ∀ y,
      IsGLB (values P K z) y ↔ IsGLB (scores P K J z) y := by
  obtain ⟨s,hs,hf,hc⟩ := h
  obtain ⟨B,hB⟩ := (hs.image Center.k).bddAbove
  refine ⟨max (firstOddAtLeast K) B,le_max_left _ _,?_⟩
  filter_upwards [hz,hc] with z hz' hh y
  have he := lower_bounds hp hk (le_max_left _ B) hz' hf
    (fun c hm => (hB (mem_image_of_mem Center.k hm)).trans (le_max_right _ _)) hh
  rw [IsGLB,IsGLB,he]

theorem CoverOn.formulas (h : CoverOn P K l) (hp : 1 ≤ P) (hk : 1 ≤ K)
    (hz : ∀ᶠ z in l, 0 ≤ z) :
    ∃ J ≥ firstOddAtLeast K, OnFilter (values P K) l ↔ OnFilter (scores P K J) l := by
  obtain ⟨J,hj,he⟩ := h.restrict hp hk hz
  refine ⟨J,hj,?_⟩
  constructor
  · rintro ⟨S,hs,hf⟩
    refine ⟨S,hs,?_⟩
    filter_upwards [he,hf] with z hm hh
    obtain ⟨f,hf,hd,hg⟩ := hh
    exact ⟨f,hf,hd,(hm _).mp hg⟩
  rintro ⟨S,hs,hf⟩
  refine ⟨S,hs,?_⟩
  filter_upwards [he,hf] with z hm hh
  obtain ⟨f,hf,hd,hg⟩ := hh
  exact ⟨f,hf,hd,(hm _).mpr hg⟩

theorem global_left (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hl : CoverOn P K (𝓝[<] t)) : OnFilter (values P K) (𝓝[<] t) := by
  obtain ⟨J,hj,he⟩ := hl.formulas hp hk
    (eventually_of_mem (Ioo_mem_nhdsLT ht) fun _ hz => hz.1.le)
  exact he.mpr (band_left hp hk hj ht)

theorem global_location (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 ≤ t)
    (hr : RightCover P K t) (hi : ¬FiniteFormulas P K t) :
    0 < t ∧ t ∈ valid P K ∧ firstCoeff P (firstOddAtLeast K) t = 0 := by
  obtain ⟨J,hj,he⟩ := (show CoverOn P K (𝓝[>] t) from hr).formulas hp hk
    (eventually_of_mem self_mem_nhdsWithin fun _ hz => ht.trans (le_of_lt hz))
  obtain ⟨ht',_,hf⟩ := right_location hp hk hj ht (fun hm => hi (he.mpr hm))
  exact ⟨ht',Classical.byContradiction fun hv => hi (fixed_of_failure hp hk ht hv hr).finite,hf⟩

end Patterns.Weighted.CriticalOrder
