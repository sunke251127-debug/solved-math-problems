import Patterns.AxisBandColumn

/-!
# Recover a finite witness without changing the column

A failed interval in one column has an actual crossing at its
left end inside the cap. Even if lengths were unbounded in the
original description, one fixed length fails on a right interval.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint LocalAxis LongPattern LastShift CriticalOrder Filter Set Topology

variable {P K J N : ℕ} {s : Side} {a b t z : ℝ} {c : Center}

theorem point_of_side (ht : 0 < t) (hc : c.fits P K) (hv : t ∈ cap P K)
    (h : ColumnPass P K c t) (hf : ∃ᶠ z in s.near t, fails P K c z) :
    Point P K s t c := by
  have he : ∃ᶠ z in 𝓝 t, fails P K c z := hf.filter_mono (s.le t)
  obtain ⟨z,⟨_,hi,_⟩,hz⟩ := (he.and_eventually (lt_mem_nhds ht)).exists
  have hs := (c.row_transfer c.k hz.le ht).2 hi
  have hl : reference P K t ≤ c.gap t := h c.n c.hn hs
  refine ⟨hv,h,⟨hc,hs,(hl.eq_of_not_lt ?_).symm⟩,Side.stabilize (fails_pieces P K c) ht hf⟩
  intro hg
  have hh := (reference_continuousAt P K ht.le).eventually_lt (c.gap_continuousAt hs) hg
  obtain ⟨_,⟨_,_,hg'⟩,hl'⟩ := (he.and_eventually hh).exists
  exact hg'.asymm hl'

theorem point_resize (hp : 1 ≤ P) (hk : 1 ≤ K) (ht : 0 < t)
    (hc : c.fits P K) (hv : t ∈ cap P K) (h : ColumnPass P K c t)
    (hf : ∀ᶠ z in s.near t, z ∈ cap P K ∧ ¬ColumnPass P K c z) :
    ∃ n, ∃ hn : 1 ≤ n, Point P K s t (resize c n hn) := by
  obtain ⟨N,hN⟩ := Ray.cap_retains hp hk c.k
  have he : ∃ᶠ z in s.near t, ∃ n ∈ Icc 1 N,
      0 < counts c z n c.k ∧ trial c z n < reference P K z :=
    (hf.mono fun z hz => short_failure (hN z hz.1 c hc le_rfl) hz.2).frequently
  obtain ⟨n,hn,hh⟩ := (frequently_exists_finite (finite_Icc 1 N)).mp he
  refine ⟨n,hn.1,point_of_side (c:=resize c n hn.1) (s:=s) ht hc hv h ?_⟩
  exact hh.mono fun _ hx => ⟨hc,hx⟩

theorem column_exit (hp : 1 ≤ P) (hk : 1 ≤ K) (ha : 0 < a)
    (h : ColumnPass P K c a) (hat : a < t) (hc : Point P K .left t c) :
    ∃ v ∈ Ico a t, (∀ z ∈ Ioo v t, ¬ColumnPass P K c z) ∧
      ∃ n, ∃ hn : 1 ≤ n, Point P K .right v (resize c n hn) := by
  have he : ∀ᶠ z in 𝓝[<] t, fails P K c z := hc.2.2.2
  obtain ⟨b,hb,hf⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨x,hx,hxt⟩ := exists_between (max_lt hat (show b < t from hb))
  obtain ⟨hax,hbx⟩ := max_lt_iff.mp hx
  have hh (z : ℝ) (hz : z ∈ Ioo b t) : ¬ColumnPass P K c z := by
    have hw : fails P K c z := hf hz
    exact fun hy => hw.2.2.not_ge (hy c.n c.hn hw.2.1)
  have hx' : x ∉ passes P K c := fun hx'' => hh x ⟨hbx,hxt⟩ hx''.2
  obtain ⟨v,hv,hav,hvx,hg⟩ := last_pass (passes_closed P K c) ⟨ha.le,h⟩ hax hx'
  have hvt := hvx.trans hxt
  have hv' := ha.trans_le hav
  have hcap := cap_initial hp hk
  have hbad (z : ℝ) (hz : z ∈ Ioo v t) : ¬ColumnPass P K c z := by
    rcases lt_or_ge z x with h'|h'
    · exact fun he' => hg ⟨hz.1,h'⟩ ⟨(hv'.trans hz.1).le,he'⟩
    exact hh z ⟨hbx.trans_le h',hz.2⟩
  refine ⟨v,⟨hav,hvt⟩,hbad,point_resize (s:=.right) hp hk hv' hc.2.2.1.1
    (hcap.down hv'.le hvt.le hc.1) hv.2 ?_⟩
  change ∀ᶠ z in 𝓝[>] v, z ∈ cap P K ∧ ¬ColumnPass P K c z
  filter_upwards [Ioo_mem_nhdsGT hvt] with z hz
  exact ⟨hcap.down (hv'.trans hz.1).le hz.2.le hc.1,hbad z hz⟩

end Patterns.Weighted.AxisBand
