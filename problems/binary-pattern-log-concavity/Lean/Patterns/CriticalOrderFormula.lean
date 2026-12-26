import Patterns.JointRational
import Patterns.JointCells

/-!
# Finite rational formulas force a single fixed optimum

Assume only that the minimum is attained on the right. The allowed
centers may form any fixed subset, even an infinite one. No derivative,
escape, or finiteness hypothesis on their scores is needed.
-/

noncomputable section
namespace Patterns.Weighted.CriticalOrder
open Axis Joint Filter Topology Set

/-- All supported values from the specified set of centers. -/
def Literal (A : Center → Prop) (V : ℝ → Set ℝ) :=
  ∀ z x, x ∈ V z ↔ ∃ c : Center, A c ∧ 0 < c.row z c.k ∧ x = c.gap z

def Realizes (A : Center → Prop) (V : ℝ → Set ℝ) (c : Center) (z : ℝ) :=
  A c ∧ 0 < c.row z c.k ∧ IsLeast (V z) (c.gap z)

def Formulas (V : ℝ → Set ℝ) (t : ℝ) : Prop :=
  ∃ S : Set Branch, S.Finite ∧ ∀ᶠ z in 𝓝[>] t, ∃ f ∈ S,
    f.den.eval z ≠ 0 ∧ IsGLB (V z) (f.value z)

variable {A : Center → Prop} {V : ℝ → Set ℝ} {s : Set Center} {t z : ℝ} {c : Center}

theorem Literal.closed (h : Literal A V) (hz : 0 < z)
    (he : ∃ᶠ y in 𝓝[>] z, Realizes A V c y) : Realizes A V c z := by
  obtain ⟨y,hy,hy'⟩ := (he.and_eventually self_mem_nhdsWithin).exists
  have hc := (c.row_transfer c.k (hz.trans hy').le hz).2 hy.2.1
  refine ⟨hy.1,hc,(h _ _).mpr ⟨c,hy.1,hc,rfl⟩,?_⟩
  intro x hx
  obtain ⟨d,hd,hs,rfl⟩ := (h _ _).mp hx
  by_contra! hl
  have hg := (d.gap_continuousAt hs).eventually_lt (c.gap_continuousAt hc) hl
  obtain ⟨w,hw,hw',hgt⟩ :=
    (he.and_eventually ((hg.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  exact hw'.not_ge (hw.2.2.2 ((h _ _).mpr
    ⟨d,hd,(d.row_transfer _ hz.le (hz.trans hgt)).2 hs,rfl⟩))

theorem Literal.finite (h : Literal A V) (ht : 0 ≤ t)
    (ha : ∀ᶠ z in 𝓝[>] t, ∃ c, Realizes A V c z) (hf : Formulas V t) :
    ∃ s : Set Center, s.Finite ∧ ∀ᶠ z in 𝓝[>] t, ∃ c ∈ s, Realizes A V c z := by
  obtain ⟨S,hs,he⟩ := hf
  obtain ⟨s,hs',hgen⟩ := finite_selection A hs
  obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and ha)
  refine ⟨s,hs',?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with z hz
  have hp := ht.trans_lt hz.1
  have hw : ∃ᶠ y in 𝓝[>] z, ∃ c ∈ s, Realizes A V c y := by
    refine ((hgen z hp.le).and_eventually (Ioo_mem_nhdsGT hz.2)).mono ?_
    rintro y ⟨hy,hy'⟩
    obtain ⟨⟨f,hf,hd,hv⟩,c,hc⟩ := hh ⟨hz.1.trans hy'.1,hy'.2⟩
    obtain ⟨d,hs,hf',hi,he⟩ := hy f hf hd c hc.1 hc.2.1 (hc.2.2.isGLB.unique hv)
    exact ⟨d,hs,hf',hi,he.symm ▸ hc.2.2⟩
  obtain ⟨c,hc,hw'⟩ := (frequently_exists_finite hs').mp hw
  exact ⟨c,hc,h.closed hp hw'⟩

theorem Literal.select (h : Literal A V) (ht : 0 ≤ t) (hs : s.Finite)
    (he : ∀ᶠ z in 𝓝[>] t, ∃ c ∈ s, Realizes A V c z) :
    ∃ c ∈ s, ∀ᶠ z in 𝓝[>] t, Realizes A V c z := by
  obtain ⟨c,hc,hw⟩ := (frequently_exists_finite hs).mp he.frequently
  obtain ⟨y,hy,hy'⟩ := (hw.and_eventually self_mem_nhdsWithin).exists
  have hu : ∀ᶠ z in 𝓝[>] t, ∀ d ∈ s, A d →
      ¬(0 < d.row z d.k ∧ 0 < c.row z c.k ∧ d.gap z < c.gap z) := by
    apply (eventually_all_finite hs).mpr
    intro d hd
    by_cases ha : A d
    · refine (((comparison_pieces d c).right ht).resolve_left ?_).mono fun _ hz _ => hz
      intro hh
      obtain ⟨z,hz,hi,_,hl⟩ := (hw.and_eventually hh).exists
      exact hl.not_ge (hz.2.2.2 ((h _ _).mpr ⟨d,ha,hi,rfl⟩))
    exact Eventually.of_forall fun _ hd' => (ha hd').elim
  refine ⟨c,hc,?_⟩
  filter_upwards [he,hu,self_mem_nhdsWithin] with z hz hh hz'
  obtain ⟨d,hd,hv⟩ := hz
  have hi := (c.row_transfer _ (ht.trans (le_of_lt hy')) (ht.trans_lt hz')).2 hy.2.1
  have hl := le_of_not_gt (fun hg => hh d hd hv.1 ⟨hv.2.1,hi,hg⟩)
  exact ⟨hy.1,hi,(h _ _).mpr ⟨c,hy.1,hi,rfl⟩,fun _ hx => hl.trans (hv.2.2.2 hx)⟩

theorem Literal.formulas_iff (h : Literal A V) (ht : 0 ≤ t)
    (ha : ∀ᶠ z in 𝓝[>] t, ∃ c, Realizes A V c z) :
    Formulas V t ↔ ∃ c, ∀ᶠ z in 𝓝[>] t, Realizes A V c z := by
  constructor
  · intro hf
    obtain ⟨s,hs,he⟩ := h.finite ht ha hf
    obtain ⟨c,_,hc⟩ := h.select ht hs he
    exact ⟨c,hc⟩
  rintro ⟨c,hc⟩
  refine ⟨{branch c},finite_singleton _,?_⟩
  filter_upwards [hc] with z hz
  obtain ⟨hd,he⟩ := branch_spec c hz.2.1
  exact ⟨branch c,rfl,hd.ne',he.symm ▸ hz.2.2.isGLB⟩

theorem global_formulas {P K : ℕ} (ht : 0 ≤ t)
    (ha : ∀ᶠ z in 𝓝[>] t, ∃ c, optimizer P K c z) :
    FiniteFormulas P K t ↔ fixedMinimum P K t :=
  Literal.formulas_iff (A:=fun c => c.fits P K) (V:=values P K) (fun _ _ => Iff.rfl) ht ha

end Patterns.Weighted.CriticalOrder
