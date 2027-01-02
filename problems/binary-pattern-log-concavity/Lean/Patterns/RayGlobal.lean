import Patterns.RayOutside

/-!
# A global finite formula criterion

For the value, one literal finite table on the entire nonnegative
axis is equivalent to allowing finitely many arbitrary real rational
functions. The sole obstruction is a right-hand switch at the root.
-/

noncomputable section
namespace Patterns.Weighted.Ray
open Axis Joint LongPattern CriticalOrder Filter Topology Set

variable {P K J N : ℕ} {t : ℝ}

def OneTable (P K J : ℕ) :=
  ∃ N, ∀ z : ℝ, 0 ≤ z → Records P K J N z

def FiniteLaws (P K J : ℕ) :=
  ∃ S : Set Branch, S.Finite ∧ ∀ z : ℝ, 0 ≤ z → ∃ f ∈ S,
    f.den.eval z ≠ 0 ∧ IsGLB (scores P K J z) (f.value z)

theorem OneTable.finite (h : OneTable P K J) : FiniteLaws P K J := by
  obtain ⟨N,hN⟩ := h
  refine ⟨_,(references_finite P K).union ((list_finite P K J N).image branch),?_⟩
  intro z hz
  obtain ⟨y,hy,hl⟩ := hN z hz
  rcases hl.1 with rfl|⟨c,⟨hc,hs⟩,rfl⟩
  · obtain ⟨f,hf,hd,hh⟩ := reference_choice P K hz
    exact ⟨f,.inl hf,hd,hh.symm ▸ hy⟩
  obtain ⟨hd,hh⟩ := branch_spec c hs
  exact ⟨_,.inr (mem_image_of_mem _ hc),hd.ne',hh.symm ▸ hy⟩

theorem FiniteLaws.right (h : FiniteLaws P K J) (ht : 0 ≤ t) :
    Formulas (scores P K J) t := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact he z (ht.trans (le_of_lt hz))

theorem at_root (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    (ht : 0 < t) (hr : firstCoeff P (firstOddAtLeast K) t = 0)
    (h : Formulas (scores P K J) t) : OneTable P K J := by
  obtain ⟨c,hc⟩ := (band_formulas hp hk hj ht hr).mp h
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  obtain ⟨N,hN⟩ := cap_table hp hk hj
  rw [cap_eq hp hk ht hr] at hN
  obtain ⟨M,hM⟩ := beyond hp hk hj ht hr ha
  refine ⟨max N (max c.n M),?_⟩
  intro z hz
  rcases le_or_gt z t with h₁|h₁
  · exact (records (hN z ⟨hz,h₁⟩)).mono (le_max_left _ _)
  rcases lt_or_ge z a with h₂|h₂
  · have hw : bandBest P K J c z := he ⟨h₁,h₂⟩
    exact records_of_best hp hk hj hz hw ((le_max_left _ _).trans (le_max_right _ _))
  exact (hM z h₂).mono ((le_max_right _ _).trans (le_max_right _ _))

theorem table_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    OneTable P K J ↔ ∀ t : ℝ, 0 ≤ t → Formulas (scores P K J) t := by
  refine ⟨fun h _ ht => h.finite.right ht,?_⟩
  intro h
  rcases le_or_gt (firstOddAtLeast K) P with hl|hl
  · obtain ⟨N,hN⟩ := whole_axis hp hk hj hl
    exact ⟨N,fun z hz => records (hN z hz)⟩
  obtain ⟨t,⟨ht,hr⟩,_⟩ := (root_iff hp (firstOddAtLeast_pos K hk)).mpr hl
  exact at_root hp hk hj ht hr (h t ht.le)

theorem finite_iff (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J) :
    FiniteLaws P K J ↔ OneTable P K J :=
  ⟨fun h => (table_iff hp hk hj).mpr (fun _ ht => h.right ht),OneTable.finite⟩

theorem obstruction (hp : 1 ≤ P) (hk : 1 ≤ K) (hj : firstOddAtLeast K ≤ J)
    {c : Center} (hc : Turning.Target P K c) :
    ¬FiniteLaws P K J ↔ ∃ t ∈ LongPattern.window P K J,
      ∃ h : CriticalOrder.Switches P K c t, ∃ᶠ z in 𝓝[>] t, h.Beats J z := by
  rw [finite_iff hp hk hj,table_iff hp hk hj]
  constructor
  · intro h
    push Not at h
    obtain ⟨t,ht,hi⟩ := h
    exact ⟨t,(band_switching_iff hp hk hj ht hc).mp hi⟩
  rintro ⟨t,hv,h,he⟩ ha
  exact (band_switching_iff hp hk hj hv.1 hc).mpr ⟨hv,h,he⟩ (ha t hv.1)

end Patterns.Weighted.Ray
