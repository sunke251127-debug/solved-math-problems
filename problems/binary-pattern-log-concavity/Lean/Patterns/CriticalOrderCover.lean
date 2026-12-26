import Patterns.CriticalOrderCriterion
import Patterns.CriticalOrderBounds

/-!
# A finite cover is equivalent to one fixed score bound

Stabilization here concerns the value. The score bound need not
retain all other ties or failures. All comparisons of infima use
a witnessed least element.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Turning LongPattern Filter Topology Set

def Matches (P K J : ℕ) (z : ℝ) :=
  ∃ y, IsLeast (scores P K J z) y ∧ IsLeast (values P K z) y

variable {P K J : ℕ} {c : Center} {t z y : ℝ}

theorem Matches.least (h : Matches P K J z) :
    IsLeast (values P K z) y ↔ IsLeast (scores P K J z) y := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨fun hl => (hl.unique hy).symm ▸ hx,fun hl => (hl.unique hx).symm ▸ hy⟩

theorem Matches.glb (h : Matches P K J z) :
    IsGLB (values P K z) y ↔ IsGLB (scores P K J z) y := by
  obtain ⟨x,hx,hy⟩ := h
  exact ⟨fun hl => (hl.unique hy.isGLB).symm ▸ hx.isGLB,
    fun hl => (hl.unique hx.isGLB).symm ▸ hy.isGLB⟩

theorem Matches.best (h : Matches P K J z) :
    c.k ≤ J ∧ optimizer P K c z ↔ bandBest P K J c z := by
  simp only [optimizer,bandBest,h.least]

theorem Matches.larger (h : Matches P K J z) {L : ℕ} (hl : J ≤ L) : Matches P K L z := by
  obtain ⟨y,⟨⟨d,hd,hi,hs,hg⟩,_⟩,hy⟩ := h
  refine ⟨y,⟨⟨d,hd,hi.trans hl,hs,hg⟩,?_⟩,hy⟩
  rintro _ ⟨e,he,_,hb,rfl⟩
  exact hy.2 ⟨e,he,hb,rfl⟩

theorem same_formulas (he : ∀ᶠ z in 𝓝[>] t, Matches P K J z) :
    FiniteFormulas P K t ↔ Formulas (scores P K J) t := by
  constructor
  · rintro ⟨S,hs,hf⟩
    refine ⟨S,hs,?_⟩
    filter_upwards [he,hf] with z hz hh
    obtain ⟨f,hf,hd,hg⟩ := hh
    exact ⟨f,hf,hd,hz.glb.mp hg⟩
  rintro ⟨S,hs,hf⟩
  refine ⟨S,hs,?_⟩
  filter_upwards [he,hf] with z hz hh
  obtain ⟨f,hf,hd,hg⟩ := hh
  exact ⟨f,hf,hd,hz.glb.mpr hg⟩

theorem cover_iff_band (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hr : firstCoeff P (firstOddAtLeast K) t = 0) :
    RightCover P K t ↔ ∃ J ≥ firstOddAtLeast K, ∀ᶠ z in 𝓝[>] t, Matches P K J z := by
  constructor
  · rintro ⟨s,hs,hf,hc⟩
    obtain ⟨B,hB⟩ := (hs.image Center.k).bddAbove
    refine ⟨max (firstOddAtLeast K) B,le_max_left _ _,?_⟩
    filter_upwards [hc,self_mem_nhdsWithin] with z hz hz'
    obtain ⟨d,hd,hg⟩ := band_attained hp hk (le_max_left _ B) ht hr hz'
    have hl := hd.2.2.2
    refine ⟨d.gap z,hl,?_,?_⟩
    · exact ⟨d,hd.2.1,hd.2.2.1,rfl⟩
    rintro _ ⟨e,he,hi,rfl⟩
    by_contra! hh
    obtain ⟨f,hf',n,hn,hs',hu⟩ := hz e ⟨he,hi,hh.trans hg⟩
    have hle : f.k ≤ max (firstOddAtLeast K) B :=
      (hB (mem_image_of_mem Center.k hf')).trans (le_max_right _ _)
    exact hh.not_ge ((hl.2 ⟨resize f n hn,hf f hf',hle,hs',rfl⟩).trans hu)
  rintro ⟨J,_,hh⟩
  refine ⟨_,(LastShift.column_count P K J (bound J (t+1))).1,fun _ h => h.1,?_⟩
  filter_upwards [hh,within one_pos t] with z hz hu d hd
  obtain ⟨_,⟨⟨e,he,hi,hs,rfl⟩,_⟩,hl⟩ := hz
  have hg := hl.2 (show d.gap z ∈ values P K z from ⟨d,hd.1,hd.2.1,rfl⟩)
  have hb := below hp hk (ht.trans hu.1).le hu.2 he hi hs (hg.trans hd.2.2.le)
  exact ⟨resize e 1 le_rfl,⟨he,hi,hb,rfl⟩,e.n,e.hn,hs,hg⟩

theorem Switches.global_envelope (h : Switches P K c t) (hk : 1 ≤ K)
    (hv : t ∈ valid P K) (hr : RightCover P K t) :
    ∃ J ≥ firstOddAtLeast K, (early P K J t).Finite ∧
      (∀ᶠ z in 𝓝[>] t, ∀ y, IsLeast (values P K z) y ↔ IsLeast (candidates h J z) y) ∧
      (¬FiniteFormulas P K t ↔ ∃ᶠ z in 𝓝[>] t, h.Beats J z) := by
  obtain ⟨J,hj,he⟩ := (cover_iff_band h.hp hk h.root_pos h.root).mp hr
  have hw := LongPattern.valid_subset h.hp hk hj hv
  refine ⟨J,hj,early_finite h.hp hk hj h.root_pos hw,?_,
    (not_congr (same_formulas he)).trans (h.infinite_iff hk hj hw)⟩
  filter_upwards [h.split hk hj hw,he] with z r hm y
  exact hm.least.trans r.least_iff

end Patterns.Weighted.CriticalOrder
